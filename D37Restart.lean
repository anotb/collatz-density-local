module

public import Level.Five.GateNarrowActivePair
public import Level.Five.GateNarrowMidInput

/-! Rebase the Active grid on a supplied family at date 25.
    Before that date there are no active words or bookings. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Restart
open Finset CollatzPosDens.Level.FixedTime Five
open CollatzPosDens hiding scale
open Active (d nextQ d_le power_pay boff_count_bound lo hi window block tails extendWeight scale curQ look value suffixLaw
             mem_block mem_window grid mem_tails tails_sum)

/-- The extra 32 dates are admitted only for the supplied generation. -/
def span (j : ℕ) : Finset ℕ := if j = 25 then Icc 12869 14606 else window j

theorem span_start : span 25 = Icc 12869 14606 := by
  rw [span, ite_eq_left rfl]

theorem span_old {j : ℕ} (h : j ≠ 25) : span j = window j := by
  rw [span, ite_eq_right h]

theorem mem_span {S j : ℕ} :
    S ∈ span j ↔ 2*d j ≤ S + lo j ∧ S ≤ 2*d j + hi j + (if j = 25 then 32 else 0) := by
  by_cases h : j = 25
  · subst j
    have h₀ : d 25 = 6776 ∧ lo 25 = 683 ∧ hi 25 = 1022 := by decide +kernel
    rw [span_start, mem_Icc, h₀.1, h₀.2.1, h₀.2.2, ite_eq_left rfl]
    omega
  rw [span_old h, mem_window, ite_eq_right h, Nat.add_zero]

theorem window_sub {j : ℕ} : window j ⊆ span j := by
  intro S h
  obtain ⟨hl,hu⟩ := mem_window.mp h
  exact mem_span.mpr ⟨hl,hu.trans (Nat.le_add_right _ _)⟩

def SeedAt (ξ : ℝ) (A : Finset BWord) : Prop :=
  ∀ u ∈ A, ones u = d 25 ∧ u.getLast? = some true ∧ u.length ∈ span 25 ∧
    ξ ≤ (boff u : ℝ) ∧ (boff u : ℝ) ≤ ξ + 1 / 2^67 + 1 / 2^79 + 500 / 2^100

def Seed (A : Finset BWord) : Prop := ∃ ξ, SeedAt ξ A

def family (A : Finset BWord) : ℕ → Finset BWord
  | 0 => ∅
  | j+1 => if j < 24 then ∅ else if j = 24 then A else
    (family A j).biUnion fun u => (block j u.length).image fun v => u ++ v

def Weighted (A : Finset BWord) (α : BWord → ℝ) : Prop :=
  ∀ j ≤ 256, ∀ u ∈ family A j, 0 ≤ α u ∧ α u ≤ 1

def Inherited (A : Finset BWord) (α : BWord → ℝ) : Prop :=
  ∀ j < 256, ∀ u ∈ family A j, ∀ v ∈ block j u.length, α (u ++ v) = α u

def Decreasing (A : Finset BWord) (α : BWord → ℝ) : Prop :=
  ∀ j < 256, ∀ u ∈ family A j, ∀ v ∈ block j u.length, α (u ++ v) ≤ α u

noncomputable def B (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) : ℝ :=
  ∑ u ∈ family A j, scale * α u * rawTerm t u

noncomputable def hist (A : Finset BWord) (α : BWord → ℝ) (t j q S : ℕ)
    (x : ResidueGroup q) : ℝ :=
  3 ^ q * ∑ u ∈ family A j with u.length = S ∧ ((bsrc u t).num : ResidueGroup q) = x,
    scale * α u * rawTerm t u

noncomputable def M (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) : ℝ :=
  ∑ u ∈ family A j, scale * α u * value t j (look j) (curQ j) u

noncomputable def drops (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) : ℝ :=
  ∑ u ∈ family A j, ∑ v ∈ block j u.length,
    (α u - α (u ++ v)) * scale * value t (j+1) (look (j+1)) (curQ (j+1)) (u ++ v)

noncomputable def booked (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) : ℝ :=
  ∑ k ∈ range j, drops A α t k

noncomputable def total (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) : ℝ :=
  M A α t j + booked A α t j

/-- Marked forecasts used after the two additional windows have ended. -/
noncomputable def mark (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ u ∈ family A j, scale * α u * rawTerm t u *
    suffixLaw (curQ j) u.length F ((bsrc u t).num : ResidueGroup (curQ j))

noncomputable def clock (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) (F : ℕ → ℝ) : ℝ :=
  mark A α t j F + booked A α t j

/-- Lower bound on the cumulative bookings and the current marked forecast. -/
def Terminal (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) : Prop :=
  ∀ β : BWord → ℝ, Weighted A β → Decreasing A β → (∀ u ∈ A, β u = α u) →
    ∀ j K : ℕ, 144 ≤ j → j < 253 → d (j+3) ≤ K → K ≤ d (j+4) →
      0.0035 ≤ booked A β t j + ∑ u ∈ family A j, scale * β u * rawTerm t u *
        suffixLaw (K - d j) u.length (clockWindow K) ((bsrc u t).num : ResidueGroup (K - d j))

/-- This input contains only data at the four finite dates. -/
structure LateInput (ξ : ℝ) (t : ℕ) (W : Finset BWord) : Prop where
  shape : ∀ u ∈ W, ones u = 211308591 ∧ u.getLast? = some true ∧
    2 * 211308591 ≤ u.length + 1172892 ∧ u.length ≤ 2 * 211308591 + 1172892 ∧
    ξ ≤ (boff u : ℝ) ∧ (boff u : ℝ) ≤ ξ + 1 / 2 ^ 67 + 1 / 2 ^ 78
  upper : ∀ k ∈ ({0, 11798941, 26258555, 38539885} : Finset ℕ),
    3 * 2 ^ 65 * ∑ u ∈ W, lateRaw t k u ≤ 100
  central : 0.004 ≤ 3 * 2 ^ 65 * ∑ u ∈ W, ∑ v ∈ lateCentral u.length, rawTerm t (u ++ v)


variable {A : Finset BWord} {α : BWord → ℝ} {i j n : ℕ} {u w v : BWord}

theorem family_start (A : Finset BWord) : family A 25 = A := by
  rw [family, ite_eq_right (by decide), ite_eq_left rfl]

theorem family_before (A : Finset BWord) (hj : j < 25) : family A j = ∅ := by
  cases j with
  | zero => rw [family]
  | succ j => rw [family, ite_eq_left (by omega)]

theorem family_ge (hu : u ∈ family A j) : 25 ≤ j := by
  by_contra! h
  rw [family_before A h] at hu
  exact notMem_empty _ hu

theorem mem_family (hs : 25 ≤ j) :
    w ∈ family A (j + 1) ↔ ∃ u ∈ family A j, ∃ v ∈ block j u.length, u ++ v = w := by
  rw [family, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [mem_biUnion, mem_image]

theorem family_shape (hA : Seed A) (hj : j ≤ 256) (hw : w ∈ family A j) :
    ones w = d j ∧ w.getLast? = some true ∧ w.length ∈ span j := by
  have hs := family_ge hw
  induction j, hs using Nat.le_induction generalizing w with
  | base =>
    rw [family_start] at hw
    obtain ⟨_, hseed⟩ := hA
    obtain ⟨ho,he,hm,_⟩ := hseed w hw
    exact ⟨ho,he,hm⟩
  | succ j hs ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := (mem_family hs).mp hw
    obtain ⟨ho, ht, hlen⟩ := mem_block.mp hv
    have hn : v ≠ [] := by rintro rfl; simp at ht
    have hp := (ih (by omega) hu).1
    have hlt := (grid hj).lt
    rw [ones_append, hp, ho, List.getLast?_append_of_ne_nil u hn, List.length_append]
    exact ⟨Nat.add_sub_of_le hlt.le, ht, window_sub hlen⟩

theorem family_shape_old (hA : Seed A) (hj : j ≤ 256) (hw : w ∈ family A j)
    (h25 : j ≠ 25) :
    ones w = d j ∧ w.getLast? = some true ∧ w.length ∈ window j := by
  rw [← span_old h25]
  exact family_shape hA hj hw

theorem family_prefix (hA : Seed A) (hj : j ≤ 256) : BPrefixFree (family A j) :=
  seed_prefix_free (k := d j) fun _ hw =>
    ⟨(family_shape hA hj hw).1, (family_shape hA hj hw).2.1⟩

theorem family_head (_hA : Seed A) (hs : 25 ≤ i) (hij : i ≤ j) (hw : w ∈ family A j) :
    ∃ u ∈ family A i, u <+: w := by
  induction j, hij using Nat.le_induction generalizing w with
  | base => exact ⟨w, hw, List.prefix_refl _⟩
  | succ j hij ih =>
    obtain ⟨u, hu, v, _, rfl⟩ := (mem_family (hs.trans hij)).mp hw
    obtain ⟨z, hz, hzu⟩ := ih hu
    exact ⟨z, hz, hzu.trans (List.prefix_append _ _)⟩

theorem family_sum (hA : Seed A) (hs : 25 ≤ j) (hj : j ≤ 256) {β : Type*} [AddCommMonoid β] (f : BWord → β) :
    ∑ w ∈ family A (j + 1), f w = ∑ u ∈ family A j, ∑ v ∈ block j u.length, f (u ++ v) := by
  rw [family, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact seed_prefix_sum (family_prefix hA hj) (fun u => block j u.length) f

theorem family_sum_add (hA : Seed A) (hs : 25 ≤ j) (hj : j + n ≤ 256) {β : Type*} [AddCommMonoid β]
    (f : BWord → β) :
    ∑ w ∈ family A (j + n), f w =
      ∑ u ∈ family A j, ∑ v ∈ tails j n u.length, f (u ++ v) := by
  induction n generalizing f with
  | zero => simp [tails]
  | succ n ih =>
    rw [Nat.add_succ, family_sum hA (j := j+n) (by omega) (by omega), ih (by omega)]
    refine sum_congr rfl fun u _ => ?_
    rw [tails_sum (by omega)]
    simp only [List.length_append, List.append_assoc]

theorem extendWeight_eq (hA : Seed A) (α : BWord → ℝ) (hu : u ∈ A) (h : u <+: w) :
    extendWeight A α w = α u := by
  have hp : BPrefixFree A := by simpa only [family_start] using family_prefix hA (j := 25) (by decide)
  rw [extendWeight, sum_eq_single_of_mem u (mem_filter.mpr ⟨hu,h⟩)]
  intro z hz hne
  obtain ⟨hz, hzw⟩ := mem_filter.mp hz
  rcases List.prefix_or_prefix_of_prefix hzw h with he | he
  · exact (hne (hp z hz u hu he)).elim
  exact (hne (hp u hu z hz he).symm).elim

theorem extendWeight_inherited (hA : Seed A) (α : BWord → ℝ) : Inherited A (extendWeight A α) := by
  intro j _ u hu v _
  obtain ⟨w, hw, hw'⟩ := family_head hA le_rfl (family_ge hu) hu
  rw [family_start] at hw
  rw [extendWeight_eq hA α hw (hw'.trans (List.prefix_append _ _)), extendWeight_eq hA α hw hw']

theorem extendWeight_weighted (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) :
    Weighted A (extendWeight A α) := by
  intro j _ u hu
  obtain ⟨w, hw, hw'⟩ := family_head hA le_rfl (family_ge hu) hu
  rw [family_start] at hw
  rw [extendWeight_eq hA α hw hw']
  exact hα w hw

theorem inherited_decreasing (hα : Inherited A α) : Decreasing A α :=
  fun j hj u hu v hv => (hα j hj u hu v hv).le

theorem weight_tails (hα : Decreasing A α) (hj : j + n ≤ 256) (hu : u ∈ family A j)
    (hv : v ∈ tails j n u.length) : u ++ v ∈ family A (j + n) ∧ α (u ++ v) ≤ α u := by
  induction n generalizing v with
  | zero =>
    rw [tails, mem_singleton] at hv
    simpa [hv] using hu
  | succ n ih =>
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_tails.mp hv
    obtain ⟨hm, hl⟩ := ih (by omega) hz
    have hw' : w ∈ block (j + n) (u ++ z).length := by rwa [List.length_append]
    rw [← List.append_assoc, Nat.add_succ]
    exact ⟨(mem_family (family_ge hm)).mpr ⟨_,hm,_,hw',rfl⟩, (hα _ (by omega) _ hm _ hw').trans hl⟩

theorem one_weighted (A : Finset BWord) : Weighted A (fun _ => 1) :=
  fun _ _ _ _ => ⟨zero_le_one, le_rfl⟩

theorem one_inherited (A : Finset BWord) : Inherited A (fun _ => 1) :=
  fun _ _ _ _ _ _ => rfl

theorem B_start (hA : Seed A) (α : BWord → ℝ) (t : ℕ) {n : ℕ} (hn : n ≤ 231) :
    B A α t (25+n) = ∑ u ∈ A, ∑ v ∈ tails 25 n u.length,
      scale * α (u ++ v) * rawTerm t (u ++ v) := by
  rw [B, family_sum_add hA le_rfl (by omega : 25+n ≤ 256), family_start]

theorem total_start (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) :
    total A α t 25 = ∑ u ∈ A, scale * α u * value t 25 (look 25) (curQ 25) u := by
  have h : booked A α t 25 = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [drops, family_before A (mem_range.mp hi), sum_empty]
  rw [total, h, add_zero, M, family_start]

section Packing
variable {S q : ℕ}

theorem packing_span (hj : j < 256) (hq : q ≤ nextQ j) (hs : S ∈ span j) :
    (3 : ℝ) ^ (q + d j) / 2 ^ S ≤ 1 / 2 ^ 77 := by
  have h1 := (grid hj).pack
  have h2 := (mem_span.mp hs).1
  have h3 := d_le (i := j) (j := j + 4) (by omega) (by omega)
  unfold nextQ at hq
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact power_pay (by omega)

theorem block_offset_span (hj : j < 256) (hs : u.length ∈ span j) (hu : ones u = d j)
    (hv : ones v = d (j + 1) - d j) :
    (bwt u : ℝ) * (boff v : ℝ) ≤ 1 / 2 ^ 100 := by
  have hp : (3 : ℝ) ^ (d j + ones v) * 2 ^ 100 ≤ 2 ^ (u.length + ones v) := by
    have h1 := (grid hj).offset
    have h2 := (mem_span.mp hs).1
    exact power_pay (by omega)
  have hwt : (bwt u : ℝ) = 3 ^ d j / 2 ^ u.length := by simp [bwt, hu]
  rw [hwt]
  refine (mul_le_mul_of_nonneg_left
    ((boff_count_bound v).trans (sub_le_self _ zero_le_one)) (by positivity)).trans ?_
  rw [div_pow, div_mul_div_comm, ← pow_add, ← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hp

end Packing

private theorem offset_at {ξ : ℝ} (hA : SeedAt ξ A) (hj : j ≤ 256)
    (hu : u ∈ family A j) :
    ξ ≤ (boff u : ℝ) ∧
    (boff u : ℝ) ≤ ξ + 1 / 2 ^ 67 + 1 / 2 ^ 79 + 500 / 2 ^ 100 + j / 2 ^ 100 := by
  have hs := family_ge hu
  induction j, hs using Nat.le_induction generalizing u with
  | base =>
    rw [family_start] at hu
    obtain ⟨hl, hh⟩ := (hA _ hu).2.2.2
    exact ⟨hl, hh.trans (le_add_of_nonneg_right (by positivity))⟩
  | succ j hs ih =>
    obtain ⟨w, hw, v, hv, rfl⟩ := (mem_family hs).mp hu
    obtain ⟨hl, hh⟩ := ih (by omega) hw
    obtain ⟨ho, _, hlen⟩ := family_shape ⟨_, hA⟩ (by omega) hw
    have hup := block_offset_span hj hlen ho (mem_block.mp hv).1
    have hn : (0 : ℝ) ≤ bwt w * (boff v : ℝ) :=
      mul_nonneg (Rat.cast_nonneg.mpr (bwt_pos w).le) (Rat.cast_nonneg.mpr (boff_nonneg v))
    rw [boff_append, Rat.cast_add, Rat.cast_mul, Nat.cast_succ]
    exact ⟨hl.trans (le_add_of_nonneg_right hn), by linarith only [hh,hup]⟩

theorem family_offset {ξ : ℝ} (hA : SeedAt ξ A) (hj : j ≤ 256) (hu : u ∈ family A j) :
    ξ ≤ (boff u : ℝ) ∧ (boff u : ℝ) ≤ ξ + 1 / 2 ^ 67 + 1 / 2 ^ 78 := by
  obtain ⟨hl, hh⟩ := offset_at hA hj hu
  have hj' : (j : ℝ) ≤ 256 := by exact_mod_cast hj
  exact ⟨hl, by linarith only [hh,hj']⟩

#print axioms span_start
#print axioms family_shape
#print axioms family_sum_add
#print axioms family_offset
#print axioms weight_tails
#print axioms B_start
#print axioms total_start
end CollatzLocal.Narrow.DensityRoute.Port.Restart
end
