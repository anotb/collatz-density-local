module

public import Level.Count.Comparison.ErrorBands
public import Level.Count.Comparison.LateSeedLift

/-!
# Residual trits after a stopped prefix

Projection at any precision containing the fixed bits of the ternary
cylinder commutes with the affine transfer. The shifted interval loses
exactly one trit for each one. Total projectionVariation is scaled only by the
fair probability of the binary prefix.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {q m n k : ℕ} {u v : BWord}

private theorem zero_reduction (hk : k ≤ q) (x : ResidueGroup q) :
    (3 : ResidueGroup q) ^ k * x = 0 ↔ residueReduction (Nat.sub_le q k) x = 0 := by
  have h : (3 : ResidueGroup q) ^ k * x = ((3 ^ k * x.val : ℕ) : ResidueGroup q) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [h, ZMod.natCast_eq_zero_iff, residueReduction_eq_zero_iff]
  refine Iff.trans ?_ (Nat.mul_dvd_mul_iff_left (by positivity : 0 < (3 : ℕ) ^ k))
  rw [← pow_add, Nat.add_sub_cancel' hk]

private theorem zero_shift (hk : k ≤ m) (hm : m ≤ q) (x : ResidueGroup q) (H : ℕ) :
    (3 : ResidueGroup q) ^ m * x = 0 ↔
      3 ^ (m - k) * residueReduction (Nat.sub_le q k) (x * 2⁻¹ ^ H) = 0 := by
  have hu : IsUnit ((2 : ResidueGroup q)⁻¹ ^ H) := by
    have h := Marked.unit_shift (isUnit_one : IsUnit (1 : ResidueGroup q)) H
    simpa using h
  rw [zero_reduction hm, zero_reduction (Nat.sub_le_sub_right hm k),
    residueReduction_residueReduction, map_mul, (hu.map _).mul_left_eq_zero]
  have he : q - k - (m - k) = q - m := by omega
  have hh (r : ℕ) (hr : r ≤ q) (h : r = q - m) :
      residueReduction (Nat.sub_le q m) x = 0 ↔ residueReduction hr x = 0 := by
    subst r
    rfl
  exact hh _ _ he

private theorem lawFT_projection (hm : m ≤ q) (g : ResidueGroup q → ℝ)
    (x : ResidueGroup q) :
    lawFT (proj m g) x = if 3 ^ m * x = 0 then lawFT g x else 0 := by
  rw [lawFT, fxDft_proj hm, mul_ite, mul_zero, lawFT]

theorem project_prefix (hu : ones u ≤ m) (hm : m ≤ q)
    (g : ResidueGroup (q - ones u) → ℝ) :
    proj m (bT q (q - ones u) u g) =
      bT q (q - ones u) u (proj (m - ones u) g) := by
  refine lawFT_ext fun x => ?_
  rw [lawFT_projection hm, lawFT_bT u (hu.trans hm), lawFT_bT u (hu.trans hm),
    lawFT_projection (Nat.sub_le_sub_right hm (ones u)), mul_ite, mul_zero]
  simp only [← zero_shift hu hm]

theorem detail_prefix (hu : ones u ≤ m) (hm : m ≤ n) (hn : n ≤ q)
    (g : ResidueGroup (q - ones u) → ℝ) :
    detail m n (bT q (q - ones u) u g) =
      bT q (q - ones u) u (detail (m - ones u) (n - ones u) g) := by
  unfold detail
  rw [project_prefix hu (hm.trans hn), project_prefix (hu.trans hm) hn]
  exact (bT_sub u (proj (n - ones u) g) (proj (m - ones u) g)).symm

noncomputable def projectionVariation (m n : ℕ) (f : ResidueGroup q → ℝ) : ℝ :=
  residueAvg q (fun x => |detail m n f x|) / 2

theorem variation_prefix (hu : ones u ≤ m) (hm : m ≤ n) (hn : n ≤ q)
    (g : ResidueGroup (q - ones u) → ℝ) :
    projectionVariation m n (bT q (q - ones u) u g) =
      ((2 : ℝ) ^ u.length)⁻¹ * projectionVariation (m - ones u) (n - ones u) g := by
  rw [projectionVariation, detail_prefix hu hm hn, residueAvg_abs_bT (by omega), projectionVariation, mul_div_assoc]

/-- Concatenating two prefixes is composition at the exact intermediate depth. -/
theorem prefix_transfer {r : ℕ} (hr : r = k + ones v) (hq : r + ones u ≤ q)
    (g : ResidueGroup k → ℝ) (y : ResidueGroup q) :
    bT q k (u ++ v) g y = bT q r u (bT r k v g) y := by
  subst r
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, (a : ResidueGroup q) = y := ⟨y.val, by simp⟩
  rw [bT_intCast (by rw [ones_append]; omega) g a, bT_intCast hq _ a]
  have he : BValid (a : ℚ) (u ++ v) ↔ BValid (a : ℚ) u ∧ BValid (bsrc u a) v :=
    bvalid_append_iff
  by_cases h : BValid (a : ℚ) u
  · obtain ⟨z, hz⟩ := bvalid_iff_exists_int.mp h
    rw [ite_eq_left h, hz, Rat.num_intCast, bT_intCast le_rfl g z]
    rw [hz] at he
    by_cases h' : BValid (z : ℚ) v
    · rw [ite_eq_left (he.mpr ⟨h, h'⟩), ite_eq_left h', bsrc_append, hz, bwt_append]
      push_cast
      ring
    · rw [ite_eq_right (fun hv => h' (he.mp hv).2), ite_eq_right h', mul_zero]
  · rw [ite_eq_right (fun hv => h (he.mp hv).1), ite_eq_right h]

variable {A D : Finset BWord}

def afterSet (D : Finset BWord) (u : BWord) : Finset BWord :=
  (D.filter (fun w => u <+: w)).image fun w => w.drop u.length

theorem mem_afterSet : v ∈ afterSet D u ↔ u ++ v ∈ D := by
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨hw, z, rfl⟩ := mem_filter.mp hw
    simpa using hw
  · intro hv
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hv, List.prefix_append _ _⟩, by simp⟩

theorem afterSet_free (hd : BPrefixFree D) (u : BWord) : BPrefixFree (afterSet D u) := by
  rintro x hx y hy ⟨z, rfl⟩
  exact List.append_cancel_left (hd _ (mem_afterSet.mp hx) _ (mem_afterSet.mp hy)
    ⟨z, by rw [List.append_assoc]⟩)

theorem refHead_split (ha : BPrefixFree A) (hq : ∀ w ∈ D, ones w ≤ q)
    (h : ∀ w ∈ D, ∃ u ∈ A, u <+: w) (y : ResidueGroup q) :
    refHead q D y = ∑ u ∈ A, bT q (q - ones u) u
      (refHead (q - ones u) (afterSet D u)) y := by
  have hd : D = A.biUnion (fun u => (afterSet D u).image (fun v => u ++ v)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨u, hu, v, rfl⟩ := h w hw
      exact mem_biUnion.mpr ⟨u, hu, mem_image.mpr ⟨v, mem_afterSet.mpr hw, rfl⟩⟩
    · intro hw
      obtain ⟨u, _, hu⟩ := mem_biUnion.mp hw
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      exact mem_afterSet.mp hv
  unfold refHead headLaw
  conv_lhs => rw [hd, seed_prefix_sum ha]
  refine sum_congr rfl fun u _ => ?_
  rw [bT_sum]
  refine sum_congr rfl fun v hv => ?_
  have ho := hq _ (mem_afterSet.mp hv)
  rw [ones_append] at ho ⊢
  dsimp only
  rw [← Nat.sub_sub]
  exact prefix_transfer (u := u) (v := v) (r := q - ones u) (k := q - ones u - ones v)
    (by omega) (by omega) (refDensity _) y

theorem refHead_mono (ha : BPrefixFree A) (hd : BPrefixFree D) (hq : ∀ w ∈ D, ones w ≤ q)
    (h : ∀ w ∈ D, ∃ u ∈ A, u <+: w) (y : ResidueGroup q) :
    refHead q D y ≤ refHead q A y := by
  rw [refHead_split ha hq h]
  refine sum_le_sum fun u _ => bT_mono u ?_ y
  refine sum_bT_refDensity_le (afterSet_free hd u) ?_
  intro v hv
  have ho := hq _ (mem_afterSet.mp hv)
  rw [ones_append] at ho
  omega

end CollatzLocal.Narrow
end
