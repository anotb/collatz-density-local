module

public import Level.Count.Selection.SelectNative
public import CollatzPosDens.Mixing.MxFiberSize

/-!
# Restricting full-trit forecasts to the native cylinder

Higher digits are averaged by the same finite translation sum before
and after removing the native address.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open CollatzPosDens Five Finset

set_option exponentiation.threshold 2500

theorem select_proj_sum {m n : ℕ} (h : m ≤ n) (f : ResidueGroup n → ℝ)
    (y : ResidueGroup n) :
    proj m f y = ((3 : ℝ) ^ (n-m))⁻¹ *
      ∑ v ∈ range (3 ^ (n-m)), f (y + (↑(3 ^ m * v : ℕ) : ResidueGroup n)) := by
  rw [proj_eq_fiberAvg h, fiberAvg, three_zpow_sub_eq_inv h]
  congr 1
  have hb := bijOn_add_three_pow_mul_residueReduction_fiber h y
  symm
  refine sum_nbij (fun v : ℕ => y + (↑(3 ^ m * v : ℕ) : ResidueGroup n)) ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro v hv
    simpa using hb.mapsTo (Set.mem_Iio.mpr (mem_range.mp hv))
  · intro v hv w hw he
    exact hb.injOn (Set.mem_Iio.mpr (mem_range.mp hv)) (Set.mem_Iio.mpr (mem_range.mp hw)) he
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := hb.surjOn (by simpa using hz)
    exact ⟨v, by simpa using hv, rfl⟩

private theorem join_cast (p d a u : ℕ) :
    (↑(a + 3 ^ p * (↑u : ResidueGroup d).val : ℕ) : ResidueGroup (p + d)) =
      ↑(a + 3 ^ p * u : ℕ) := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff, pow_add]
  exact ((Nat.mod_modEq u (3 ^ d)).mul_left' (3 ^ p)).add_left a

private theorem join_shift (p d a k v : ℕ) (x : ResidueGroup d) :
    (↑(a + 3 ^ p * (x + ↑(3 ^ k * v : ℕ)).val : ℕ) : ResidueGroup (p + d)) =
      ↑(a + 3 ^ p * x.val : ℕ) + ↑(3 ^ (p+k) * v : ℕ) := by
  have e : x + ↑(3 ^ k * v : ℕ) = ↑(x.val + 3 ^ k * v : ℕ) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [e, join_cast, ← Nat.cast_add, Nat.mul_add, ← Nat.mul_assoc, ← pow_add, Nat.add_assoc]

private theorem join_proj (p d a k : ℕ) (F : ResidueGroup (p+d) → ℝ) (x : ResidueGroup d) :
    proj k (fun z : ResidueGroup d => F (↑(a + 3 ^ p * z.val : ℕ))) x =
      proj (p+k) F (↑(a + 3 ^ p * x.val : ℕ)) := by
  rcases le_total k d with h | h
  · rw [select_proj_sum h, select_proj_sum (Nat.add_le_add_left h p), Nat.add_sub_add_left]
    exact congrArg _ (sum_congr rfl fun v _ => congrArg F (join_shift p d a k v x))
  rw [proj_eq_of_le h, proj_eq_of_le (Nat.add_le_add_left h p)]

noncomputable def restrictNative (F : ResidueGroup 2400 → ℝ) (x : ResidueGroup 2359) : ℝ :=
  F (↑(23967703934892055739 + 3 ^ 41 * x.val : ℕ))

theorem proj_restrictNative (k : ℕ) (F : ResidueGroup 2400 → ℝ) (x : ResidueGroup 2359) :
    proj k (restrictNative F) x = restrictNative (proj (41+k) F) x :=
  join_proj 41 2359 23967703934892055739 k F x

theorem restrictNative_upperFine (F : ResidueGroup 2400 → ℝ) {t : ℕ}
    (h : t % 3 ^ 41 = 23967703934892055739) :
    restrictNative F (upperFine t) = F (↑t) := by
  unfold restrictNative upperFine
  rw [join_cast 41 2359, ← h, Nat.mod_add_div]

private theorem select_proj_zero {d : ℕ} (f : ResidueGroup d → ℝ) (x : ResidueGroup d) :
    proj 0 f x = residueAvg d f := by
  have hz (z : ResidueGroup d) :
      residueReduction (Nat.zero_le d) z = residueReduction (Nat.zero_le d) x := by
    haveI : Subsingleton (ResidueGroup 0) := inferInstanceAs (Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _
  rw [proj_eq_fiberAvg (Nat.zero_le d), fiberAvg, three_zpow_sub_eq_inv (Nat.zero_le d),
    Nat.sub_zero, residueAvg_def, filter_true_of_mem (fun z _ => hz z)]

theorem avg_restrictNative (F : ResidueGroup 2400 → ℝ) :
    residueAvg 2359 (restrictNative F) = proj 41 F (↑(23967703934892055739 : ℕ)) := by
  rw [← select_proj_zero _ 0, proj_restrictNative, restrictNative, ZMod.val_zero,
    Nat.mul_zero, Nat.add_zero]

end CollatzLocal.Narrow
end
