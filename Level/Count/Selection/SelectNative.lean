module

public import Level.Count.Selection.Select
public import Level.Five.Filters

/-!
# Uniform measure on the native cylinder

The fixed 41-trit address leaves 559 free coarse trits and 1800
further trits. Concatenating the two free digit blocks enumerates
the residual group of depth 2359 once.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Five CollatzPosDens

set_option exponentiation.threshold 2500

private theorem pair_sum (q s : ℕ) (f : ResidueGroup (q + s) → ℝ) :
    (∑ u ∈ range (3 ^ q), ∑ v ∈ range (3 ^ s), f (↑(u + 3 ^ q * v : ℕ))) =
      (3 : ℝ) ^ q * 3 ^ s * residueAvg (q+s) f := by
  rw [← sum_product', ← pow_add, residueAvg_def, mul_inv_cancel_left₀ (by positivity)]
  refine sum_bij' (fun x _ => (↑(x.1 + 3 ^ q * x.2 : ℕ) : ResidueGroup (q+s)))
    (fun y _ => (y.val % 3 ^ q, y.val / 3 ^ q)) (fun _ _ => mem_univ _) ?_ ?_ ?_
    (by intros; rfl)
  · intro y _
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), mem_range.mpr ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add]
    exact val_lt_three_pow y
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    have hlt := select_lift_lt (mem_range.mp ha) (mem_range.mp hb)
    rw [← pow_add] at hlt
    rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (mem_range.mp ha), zero_add]
  · intro y _
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- Coordinates on the cylinder after removing its 41 fixed trits. -/
def upperFine (t : ℕ) : ResidueGroup 2359 := ↑(t / 3 ^ 41 : ℕ)

private theorem join_native (u v : ℕ) :
    23967703934892055739 + 3 ^ 41 * u + 3 ^ 600 * v =
      23967703934892055739 + 3 ^ 41 * (u + 3 ^ 559 * v) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_add, Nat.add_assoc]

private theorem strip_native (u : ℕ) :
    upperFine (23967703934892055739 + 3 ^ 41 * u) = ↑u := by
  unfold upperFine
  rw [Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (by decide : 23967703934892055739 < 3 ^ 41), zero_add]

theorem native_lift_sum (f : ResidueGroup 2359 → ℝ) :
    liftSum native600 (3 ^ 600) (3 ^ 1800) (fun t => f (upperFine t)) =
      (native600.card : ℝ) * (↑(3 ^ 1800 : ℕ) : ℝ) * residueAvg 2359 f := by
  have hinj : Function.Injective fun u : ℕ => 23967703934892055739 + 3 ^ 41 * u :=
    fun _ _ h => mul_left_cancel₀ (by positivity) (Nat.add_left_cancel h)
  rw [liftSum, card_native600, native600, sum_image hinj.injOn]
  simp only [join_native, strip_native, Nat.cast_pow, Nat.cast_ofNat]
  exact pair_sum 559 1800 f

theorem native_coarse (G : ResidueGroup 2359 → ℝ) {y : ℕ} (hy : y ∈ native600) (v : ℕ) :
    proj 559 G (upperFine (y + 3 ^ 600 * v)) = proj 559 G (upperFine y) := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hy
  rw [join_native, strip_native, strip_native]
  apply proj_eq_of_residueReduction_eq (by decide)
  rw [residueReduction_natCast, residueReduction_natCast, Nat.cast_add,
    Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem native_coarse_sum (G : ResidueGroup 2359 → ℝ) :
    (∑ y ∈ native600, proj 559 G (upperFine y)) =
      (native600.card : ℝ) * residueAvg 2359 G := by
  have he := native_lift_sum (proj 559 G)
  rw [residueAvg_proj, liftSum] at he
  apply mul_left_cancel₀ (by positivity : (↑(3 ^ 1800 : ℕ) : ℝ) ≠ 0)
  rw [← mul_assoc, mul_comm (↑(3 ^ 1800 : ℕ) : ℝ) (native600.card : ℝ), he.symm, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  simp only [native_coarse G hy, sum_const, card_range, nsmul_eq_mul]

/-- Score, orthogonal sum and discarded tail on the free trits. -/
structure NativeScore (G X R : ResidueGroup 2359 → ℝ) : Prop where
  mean : 0.885 * (8.2 - 0.000000001) ≤ residueAvg 2359 G
  cap : ∀ x, proj 559 G x ≤ 0.886 * 0.376 * 136
  split : ∀ x, G x - proj 559 G x = X x + R x
  square : residueAvg 2359 (fun x => X x ^ 2) ≤ 0.041750169 ^ 2
  remainder : residueAvg 2359 (fun x => |R x|) ≤ 0.000000001

theorem select600_of_score {G X R : ResidueGroup 2359 → ℝ} {Good : ℕ → Prop}
    (h : NativeScore G X R)
    (hgood : ∀ t : ℕ, t < 3 ^ 2400 → t % 3 ^ 41 = 23967703934892055739 →
      5.765 ≤ G (upperFine t) → Good t) :
    ∃ C F : Finset ℕ, 138 * 3 ^ 559 ≤ 10000 * C.card ∧
      (∀ y ∈ C, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) ∧
      (∀ y ∈ C, 512 * #{v ∈ range (3 ^ 1800) | y + 3 ^ 600 * v ∉ F} ≤ 3 ^ 1800) ∧
      (∀ t ∈ F, t < 3 ^ 2400 ∧ Good t) := by
  classical
  let F := (range (3 ^ 2400)).filter Good
  refine select600 (F := F) (M := fun y => proj 559 G (upperFine y))
    (X := fun t => X (upperFine t)) (R := fun t => R (upperFine t)) ?_
    (fun _ ht => ⟨mem_range.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩)
  refine ⟨?_, fun _ _ => h.cap _, ?_, ?_, ?_⟩
  · rw [native_coarse_sum]
    exact mul_le_mul_of_nonneg_left h.mean (by positivity)
  · intro y hy v hv he
    have hlt : y + 3 ^ 600 * v < 3 ^ 2400 :=
      (select_lift_lt (mem_native600 hy).1 (mem_range.mp hv)).trans_eq
        (pow_add 3 600 1800).symm
    have hmod : (y + 3 ^ 600 * v) % 3 ^ 41 = 23967703934892055739 := by
      obtain ⟨u, _, rfl⟩ := mem_image.mp hy
      rw [join_native, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by decide)
    have hlo : G (upperFine (y + 3 ^ 600 * v)) < 5.765 :=
      lt_of_not_ge fun hg => he (mem_filter.mpr ⟨mem_range.mpr hlt, hgood _ hlt hmod hg⟩)
    rw [← native_coarse G hy v]
    let z := upperFine (y + 3 ^ 600 * v)
    calc
      _ = G z - X z + -R z := by rw [sub_eq_iff_eq_add.mp (h.split z)]; ring
      _ ≤ _ := add_le_add (sub_le_sub hlo.le le_rfl) (neg_le_abs _)
  · rw [native_lift_sum (fun x => X x ^ 2)]
    exact mul_le_mul_of_nonneg_left h.square (by positivity)
  · rw [native_lift_sum (fun x => |R x|)]
    exact mul_le_mul_of_nonneg_left h.remainder (by positivity)

end CollatzLocal.Narrow
end
