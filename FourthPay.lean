module

public import Level.Five.GateDownProjection
public import Level.Five.FiltersLaw

/-!
# Charging all first crossings at once

A single approximation on the largest ternary group supplies every
smaller-depth test by projection. Both the approximation error and
the square are charged to the same uniform integration bound. This
avoids a factor for the number of distinct continuation depths.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens Five Descent

variable {D : ℕ} {ι : Type*} {P : Finset ι} {q : ι → ℝ} {m : ι → ℕ} {x : ι → ℤ}

/-- The two norms of the single clipped density. -/
def Approximation (D : ℕ) : Prop :=
  ∃ Z : ResidueGroup D → ℝ,
    residueAvg D (fun y => Z y ^ 2) ≤ 8065 ∧
    residueAvg D (fun y => |refDensity D y - Z y|) ≤ 29109 / 10 ^ 15

/-- The original crossing measure, after removing distant blocks. -/
structure Accounts (D : ℕ) (P : Finset ι) (q : ι → ℝ) (m : ι → ℕ) (x : ι → ℤ) : Prop where
  nonneg : ∀ i ∈ P, 0 ≤ q i
  depth : ∀ i ∈ P, m i ≤ D
  booked : 0.00465 - 1 / 10 ^ 12 ≤ ∑ i ∈ P, q i * refDensity (m i) (x i)
  integrate : ∀ f : ResidueGroup D → ℝ, (∀ y, 0 ≤ f y) →
    ∑ i ∈ P, q i * proj (m i) f (x i) ≤ 1029134.184 * residueAvg D f

private theorem proj_sq (k : ℕ) (f : ResidueGroup D → ℝ) (x : ResidueGroup D) :
    (proj k f x) ^ 2 ≤ proj k (fun y => f y ^ 2) x := by
  let a := proj k f x
  have h := proj_mono k (f := fun y => 2 * a * f y - a ^ 2) (g := fun y => f y ^ 2)
    (fun y => by linarith only [sq_nonneg (a - f y)]) x
  rw [proj_sub, proj_const_mul, proj_const] at h
  dsimp only [a] at h
  linarith only [h]

private theorem Accounts.first (h : Accounts D P q m x) {Z : ResidueGroup D → ℝ}
    (he : residueAvg D (fun y => |refDensity D y - Z y|) ≤ 29109 / 10 ^ 15) :
    0.004619 ≤ ∑ i ∈ P, q i * proj (m i) Z (x i) := by
  let f := fun y => |refDensity D y - Z y|
  have hcost := h.integrate f (fun y => abs_nonneg _)
  have hb : (∑ i ∈ P, q i * refDensity (m i) (x i)) -
      (∑ i ∈ P, q i * proj (m i) Z (x i)) ≤ ∑ i ∈ P, q i * proj (m i) f (x i) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i hi)
    have hm := proj_mono (m i) (f := fun y => refDensity D y - Z y) (g := f)
      (fun y => le_abs_self _) (x i)
    rw [proj_sub_apply, ref_proj (h.depth i hi), residueReduction_intCast] at hm
    exact hm
  change residueAvg D f ≤ 29109 / 10 ^ 15 at he
  linarith only [h.booked, hb, hcost, he]

private theorem Accounts.second (h : Accounts D P q m x) {Z : ResidueGroup D → ℝ}
    (he : residueAvg D (fun y => Z y ^ 2) ≤ 8065) :
    ∑ i ∈ P, q i * (proj (m i) Z (x i)) ^ 2 ≤ 1029134.184 * 8065 := by
  refine le_trans ?_ ((h.integrate (fun y => Z y ^ 2) (fun y => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num)))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (proj_sq _ _ _) (h.nonneg i hi)

theorem Accounts.mass (h : Accounts D P q m x) (ha : Approximation D) :
    (0.004619 : ℝ) ^ 2 ≤ (∑ i ∈ P, q i) * (1029134.184 * 8065) := by
  obtain ⟨Z,h₂,h₁⟩ := ha
  let f := fun i => proj (m i) Z (x i)
  let a := fun i => Real.sqrt (q i)
  have he (i : ι) (hi : i ∈ P) : a i ^ 2 = q i := Real.sq_sqrt (h.nonneg i hi)
  have hcs := sum_mul_sq_le_sq_mul_sq P a (fun i => a i * f i)
  have hleft : (∑ i ∈ P, a i * (a i * f i)) = ∑ i ∈ P, q i * f i := by
    exact sum_congr rfl fun i hi => by rw [← mul_assoc, ← sq, he i hi]
  have hright : (∑ i ∈ P, (a i * f i) ^ 2) = ∑ i ∈ P, q i * f i ^ 2 := by
    exact sum_congr rfl fun i hi => by rw [mul_pow, he i hi]
  rw [hleft, hright, sum_congr rfl he] at hcs
  exact (pow_le_pow_left₀ (by norm_num) (h.first h₁) 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left (h.second h₂) (sum_nonneg h.nonneg)))

#print axioms Accounts.mass

end CollatzLocal.Narrow.Fourth
end
