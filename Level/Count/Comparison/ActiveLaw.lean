module

public import Level.Count.Comparison.ActiveFamily
import Level.FixedTime.Census

/-!
# Continuation laws at fixed trit depth

Adding a window discards some descendants. This is a pointwise
inequality in the residue of the parent, prior to any averaging.
The argument uses binary stationarity at the final block only.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {i j n q : ℕ} {v : BWord}

noncomputable def continuation (t q : ℕ) (u : BWord) : ℝ :=
  rawTerm t u * refDensity q ((bsrc u t).num : ResidueGroup q)

theorem continuation_nonneg (t q : ℕ) (u : BWord) : 0 ≤ continuation t q u :=
  mul_nonneg (rawTerm_nonneg _ _) (refDensity_nonneg _ _)

@[simp] theorem continuation_zero (t : ℕ) (u : BWord) :
    continuation t 0 u = rawTerm t u := by
  simp [continuation, refDensity, refLaw_zero_apply]

theorem append_transfer {k : ℕ} (h : k + ones v ≤ q) (t : ℕ) (u : BWord)
    (f : ResidueGroup k → ℝ) :
    rawTerm t u * bT q k v f ((bsrc u t).num : ResidueGroup q) =
      rawTerm t (u ++ v) * f ((bsrc (u ++ v) t).num : ResidueGroup k) := by
  rw [rawTerm_append, bsrc_append, bT_intCast h, mul_assoc]
  by_cases hv : BValid t u
  · have hn : ((bsrc u t).num : ℚ) = bsrc u t := (Rat.den_eq_one_iff _).mp hv
    rw [hn]
    simp only [rawTerm, ite_mul, zero_mul]
  simp only [rawTerm, ite_eq_right hv, zero_mul]

theorem law_nonneg (j n q S : ℕ) (x : ResidueGroup q) : 0 ≤ law j n q S x :=
  sum_nonneg fun _ _ => bT_nonneg (fun _ => refDensity_nonneg _ _) _

theorem value_nonneg (t j n q : ℕ) (u : BWord) : 0 ≤ value t j n q u :=
  mul_nonneg (rawTerm_nonneg _ _) (law_nonneg _ _ _ _ _)

@[simp] theorem law_zero (j q S : ℕ) : law j 0 q S = refDensity q := by
  funext x
  rw [law, tails, sum_singleton, ones_nil, Nat.sub_zero, bT_nil_self]

@[simp] theorem value_zero (t j q : ℕ) (u : BWord) :
    value t j 0 q u = continuation t q u := by rw [value, law_zero, continuation]

theorem law_le_ref (hj : j + n ≤ 259) (hq : d (j + n) - d j ≤ q)
    (S : ℕ) (x : ResidueGroup q) : law j n q S x ≤ refDensity q x := by
  apply sum_bT_refDensity_le (tails_prefix hj S)
  intro v hv
  rwa [tails_count hj hv]

theorem value_le_ref (hj : j + n ≤ 259) (hq : d (j + n) - d j ≤ q)
    (t : ℕ) (u : BWord) : value t j n q u ≤ continuation t q u :=
  mul_le_mul_of_nonneg_left (law_le_ref hj hq _ _) (rawTerm_nonneg _ _)

theorem value_expand (hj : j + n ≤ 259) (hq : d (j + n) - d j ≤ q)
    (t : ℕ) (u : BWord) :
    value t j n q u =
      ∑ v ∈ tails j n u.length, continuation t (q - ones v) (u ++ v) := by
  rw [value, law, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have h : q - ones v + ones v ≤ q := by
    rw [Nat.sub_add_cancel ((tails_count hj hv).trans_le hq)]
  exact append_transfer h t u _

theorem value_front (hj : j + (n + 1) ≤ 259) (hq : d (j + (n + 1)) - d j ≤ q)
    (t : ℕ) (u : BWord) :
    value t j (n + 1) q u =
      ∑ v ∈ block j u.length, value t (j + 1) n (q - (d (j + 1) - d j)) (u ++ v) := by
  rw [value_expand hj hq, tails_front (by omega)]
  refine sum_congr rfl fun v hv => ?_
  have hd₁ := d_lt (j := j) (by omega)
  have hd₂ := d_le (i := j + 1) (j := j + (n + 1)) (by omega) hj
  have hh : d (j + 1 + n) - d (j + 1) ≤ q - (d (j + 1) - d j) := by
    rw [show j + 1 + n = j + (n + 1) by omega]
    omega
  rw [value_expand (by omega : j + 1 + n ≤ 259) hh, List.length_append]
  refine sum_congr rfl fun w _ => ?_
  rw [ones_append, (mem_block.mp hv).1, Nat.sub_sub, List.append_assoc]

theorem value_one (hj : j + 1 ≤ 259) (hq : d (j + 1) - d j ≤ q)
    (t : ℕ) (u : BWord) :
    value t j 1 q u =
      ∑ v ∈ block j u.length, continuation t (q - ones v) (u ++ v) := by
  rw [value_expand (n := 1) hj hq, tails_sum (n := 0) (by omega)]
  simp [tails]

theorem value_succ_le (hj : j + (n + 1) ≤ 259) (hq : d (j + (n + 1)) - d j ≤ q)
    (t : ℕ) (u : BWord) : value t j (n + 1) q u ≤ value t j n q u := by
  have h₀ : j + n ≤ 259 := by omega
  have hd := d_le (Nat.le_add_right j n) h₀
  have hd' := d_lt (j := j + n) (by omega)
  have h₁ : d (j + n) - d j ≤ q := by change d (j + n + 1) - d j ≤ q at hq; omega
  rw [value_expand hj hq, tails_sum h₀, value_expand h₀ h₁]
  refine sum_le_sum fun v hv => ?_
  have hv' := tails_count h₀ hv
  have he : d (j + n + 1) - d (j + n) ≤ q - ones v := by
    change d (j + n + 1) - d j ≤ q at hq
    omega
  refine le_trans ?_ (value_le_ref (j := j + n) (n := 1) (by omega) he t (u ++ v))
  rw [value_one (by omega) he, List.length_append]
  exact le_of_eq (sum_congr rfl fun w _ => by rw [ones_append, Nat.sub_sub, List.append_assoc])

theorem value_anti (hi : i ≤ n) (hj : j + n ≤ 259) (hq : d (j + n) - d j ≤ q)
    (t : ℕ) (u : BWord) : value t j n q u ≤ value t j i q u := by
  induction n, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have hd := d_lt (j := j + n) (by omega)
    exact (value_succ_le hj hq t u).trans
      (ih (by omega) (by change d (j + n + 1) - d j ≤ q at hq; omega))

theorem law_anti (hi : i ≤ n) (hj : j + n ≤ 259) (hq : d (j + n) - d j ≤ q)
    (S : ℕ) (x : ResidueGroup q) : law j n q S x ≤ law j i q S x := by
  let u : BWord := List.replicate S false
  have hs : u.length = S := List.length_replicate
  let z : ResidueGroup q := (2 : ResidueGroup q)⁻¹ ^ S * x
  have hval : bsrc u z.val = (↑(2 ^ S * z.val : ℕ) : ℚ) := by
    simp [u, bsrc_replicate_false]
  have hx : ((bsrc u z.val).num : ResidueGroup q) = x := by
    rw [hval, Rat.num_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold z
    rw [← mul_assoc, two_pow_mul_inv_two_pow, one_mul]
  have hp : 0 < rawTerm z.val u := by
    have hb : BValid z.val u := by rw [BValid, hval, Rat.den_natCast]
    rw [rawTerm, ite_eq_left hb]
    exact Rat.cast_pos.mpr (bwt_pos _)
  have h := value_anti hi hj hq z.val u
  rw [value, value, hs, hx] at h
  exact le_of_mul_le_mul_left h hp

end CollatzLocal.Narrow.Active
end
