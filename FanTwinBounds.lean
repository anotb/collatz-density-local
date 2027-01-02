module
public import FanTwinDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform bounds for the adjacent-bit correction. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

theorem chi_small {y : ℕ} (hy : y%3 ≠ 0) : |Read.chi y| ≤ 463/1000 := by
  obtain ⟨ha,hb⟩ := maskH_bounds _ hy
  rw [Read.chi,mul_div_assoc]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem undoUnit (y : ℕ) (u : Bool) (hy : y%3 ≠ 0) : Read.undo y u % 3 ≠ 0 := by
  cases u <;> norm_num [Read.undo,bit] <;> omega

theorem sg_unit (v : Bool) : |sg v| = 1 := by cases v <;> norm_num [sg]

theorem mult_bounds (A : Finset ℕ) (r : ℕ → ℕ) (i x : ℕ) :
    0 ≤ mult A r i x ∧ mult A r i x ≤ 4/5 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (Read.signedBias_abs A r x i)
  rw [mult]
  constructor <;> linarith

theorem lift_abs (A : Finset ℕ) (r : ℕ → ℕ) (i x : ℕ) {s : ℝ} {y : ℕ} {v u : Bool}
    (hs : |s| ≤ 1) (hy : y%3 ≠ 0) (hv : legal y v) (hu : legal (move y v) u) :
    |lift A r i x s y v u| ≤ 544/1000 := by
  have hym := next_unit hy hv
  have hyv := next_unit hym hu
  have hc := chi_small hym
  have hd := chi_small (undoUnit _ (!u) hyv)
  have hP : |1 - p y v u| ≤ 732 / 1000 := by
    obtain ⟨ha,hb⟩ := abs_le.mp (chi_small hyv)
    rw [p,Read.maskP_coin _ _ hyv]
    cases u <;> apply abs_le.mpr <;> constructor <;> norm_num [Read.coin,probBit,sg] <;> linarith

  have hZ : |z A r (i+1) x| ≤ 1 := abs_le.mpr (bias_bounds _ _ _ _)
  have hQ : |peer A r i x| ≤ 1 := abs_le.mpr (bias_bounds _ _ _ _)
  have hM := mult_bounds A r i x
  have hI : |z A r (i+1) x * diag y v u +
       sg (digit (r x) i) * peer A r i x * s * side y v u| ≤
       1 * (732/1000 * (463/1000)) + 1 * 1 * (732/1000 * (463/1000)) := by
    refine (abs_add_le _ _).trans ?_
    simp only [diag,edgeB,Read.B,side,abs_mul,sg_unit]
    rw [one_mul |Read.chi (move y v)|, one_mul |peer A r i x|]
    exact add_le_add (mul_le_mul hZ (mul_le_mul hP hc (abs_nonneg _) (by norm_num))
        (by positivity) (by norm_num))
      (mul_le_mul (mul_le_mul hQ hs (abs_nonneg _) (by norm_num))
        (mul_le_mul hP hd (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num))
  rw [lift,abs_mul,abs_mul,sg_unit,mul_one,abs_of_nonneg hM.1]
  exact (mul_le_mul hM.2 hI (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem boost_bounds (A : Finset ℕ) (r : ℕ → ℕ) (x i j k : ℕ) {y : ℕ} {w : List Bool}
    (hy : y%3 ≠ 0) (hw : good y w) : 0 < boost A r x i j k y w ∧ boost A r x i j k y w ≤ 2^w.length := by
  induction w generalizing j k y with
  | nil => norm_num [boost]
  | cons v w ih =>
    cases w with
    | nil => norm_num [boost]
    | cons u w =>
      have hs : |(-1:ℝ)^k| ≤ 1 := by rw [abs_pow,abs_neg,abs_one,one_pow]
      obtain ⟨h1,h2⟩ := abs_le.mp (lift_abs A r (i+w.length) x hs hy hw.1 hw.2.1)
      obtain ⟨hp,hq⟩ := ih (j+1) (k+bit v) (next_unit hy hw.1) hw.2
      rw [boost,List.length_cons,pow_succ,mul_comm ((2:ℝ)^_)]
      constructor
      · exact mul_pos (by split <;> linarith) hp
      · exact mul_le_mul (by split <;> linarith) hq hp.le (by norm_num)

theorem boost_pos (A : Finset ℕ) (r : ℕ → ℕ) (x i j k : ℕ) {y : ℕ} {w : List Bool}
    (hy : y%3 ≠ 0) (hw : good y w) : 0 < boost A r x i j k y w :=
  (boost_bounds A r x i j k hy hw).1

theorem boost_le (A : Finset ℕ) (r : ℕ → ℕ) (x i j k : ℕ) {y : ℕ} {w : List Bool}
    (hy : y%3 ≠ 0) (hw : good y w) : boost A r x i j k y w ≤ 2^w.length :=
  (boost_bounds A r x i j k hy hw).2

end Twin

end Tide
#print axioms Tide.Twin.lift_abs
#print axioms Tide.Twin.boost_pos
#print axioms Tide.Twin.boost_le
end CollatzLocal.TritCube.Path.Fan
end
end
