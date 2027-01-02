module
public import FanTwinPer
public import FanTideMomentBox
public import Mathlib.Analysis.Complex.ExponentialBounds
import all FanTideCold
import all FanTideLiftCharge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Only the first 71 dates are outside the adjacent prediction. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

variable {A : Finset ℕ} {t : ℕ}
private theorem first71 [Tide.Pack.HighBounds] : Cold.Budget 71
    (34293/250000) (2883997378/1250000000) := by
  have s60 := Cold.part1_60
  have s61 := Cold.append_date s60 (Cold.pay60 Scalar.holds1_67)
  have s62 := Cold.append_date s61 (Cold.pay61 Scalar.holds1_68)
  have s63 := Cold.append_date s62 (Cold.pay62 Scalar.holds1_69)
  have s64 := Cold.append_date s63 (Cold.pay63 Scalar.holds1_70)
  have s65 := Cold.append_date s64 (Cold.pay64 Scalar.holds1_71)
  have s66 := Cold.append_date s65 (Cold.pay65 Scalar.holds1_72)
  have s67 := Cold.append_date s66 (Cold.pay66 Scalar.holds1_73)
  have s68 := Cold.append_date s67 (Cold.pay67 Scalar.holds1_74)
  have s69 := Cold.append_date s68 (Cold.pay68 Scalar.holds1_75)
  have s70 := Cold.append_date s69 (Cold.pay69 Scalar.holds1_76)
  have s71 := Cold.append_date s70 (Cold.pay70 Scalar.holds1_77)
  convert s71 using 1
  norm_num

private theorem at_most (u : ℝ) (hu : -1 ≤ u ∧ u ≤ 1) : entropyBit u ≤ Real.log 2 := by
  have step (z : ℝ) (h : 0 ≤ z) (hb : z ≤ 2) : z*Real.log z ≤ z*Real.log 2 := by
    rcases h.eq_or_lt with he|hp
    · rw [← he,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hp hb) h
  rw [entropyBit]
  linarith only [step (1+u) (by linarith) (by linarith),step (1-u) (by linarith) (by linarith)]

def Account (A : Finset ℕ) (r : ℕ → ℕ) (t K : ℕ) (W V : ℝ) : Prop :=
  (∑ i ∈ Ico (t-K) t, paid A r i (t-1-i)) ≤
      W * (∑ i ∈ Ico (t-K) t, bits A r i) + V + potential A r (t-K)

theorem initial [Tide.Pack.HighBounds] (hA : A.Nonempty) (r : ℕ → ℕ)
    (hx : ∀ x ∈ A, x%243=146) (ht : 72 ≤ t) (W V : ℝ)
    (hv : 2883997378/1250000000 + 50*max 0 (34293/250000 - W) ≤ V) :
    Account A r t 71 W V := by
  have h₀ :
      (∑ i ∈ Ico (t-71) t, paid A r i (t-1-i)) =
        ∑ i ∈ Ico (t-71) t, charge A r i (t-1-i) := by
    apply sum_congr rfl
    intro i hi
    have hl := (mem_Ico.mp hi).1
    rw [paid,cut,ite_eq_left (Or.inr (by omega)),sub_zero]
  let s := ∑ i ∈ Ico (t-71) t, bits A r i
  have hs : 0 ≤ s := sum_nonneg fun i _ => bits_nonneg _ _ _
  have hu : s ≤ 50 := by
    have hi (i : ℕ) : bits A r i ≤ Real.log 2 :=
      (avg_mono (g:=fun _ => Real.log 2)
        (fun x _ => at_most _ (bias_bounds A r i (r x%2^i)))).trans_eq (avg_const hA _)

    have hb : s ≤ ∑ _i ∈ Ico (t-71) t, Real.log 2 := sum_le_sum fun i _ => hi i
    rw [sum_const,Nat.card_Ico,show t-(t-71)=71 by omega,nsmul_eq_mul] at hb
    norm_num at hb
    linarith only [hb,Real.log_two_lt_d9]
  have h1 := mul_le_mul (le_max_right 0 (34293/250000-W)) hu hs (le_max_left _ _)
  unfold Account
  rw [h₀]
  refine (first71 t (by omega) hA r hx).trans ?_
  change 34293/250000*s + _ ≤ W*s + V + _
  linarith only [h1,hv,(potential_bounds hA r (t-71)).1]

end Twin

end Tide
#print axioms Tide.Twin.initial
end CollatzLocal.TritCube.Path.Fan
end
end
