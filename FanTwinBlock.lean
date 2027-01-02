module
public import FanTwinPer
public import FanTwinRecover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Price a full interval of forecasts with one common view of the path. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

variable {A : Finset ℕ} {l t : ℕ}
local notation "δ" => (1039/100000:ℝ)
local notation "γ" => (1009290063/1000000000:ℝ)
local notation "γ₀" => (1159748718/1000000000:ℝ)
local notation "β" => (329/320:ℝ)

theorem telescope (p : ℕ → ℝ) {lo hi : ℕ} (h : lo ≤ hi) :
    (∑ i ∈ Ico lo hi, (p i-p (i+1))) = p lo-p hi := by
  induction hi,h using Nat.le_induction with
  | base => simp
  | succ hi h ih =>
    rw [sum_Ico_succ_top h,ih]
    ring

theorem block (J K R : ℕ) (h L fee prob : ℝ)
    (hA : A.Nonempty) (r : ℕ → ℕ) (hx : ∀ x ∈ A, x%3 ≠ 0)
    (hw : Warm) (hv : Valid) (hs : Cubic h L fee)
    (hL : 0 < L) (hj : 144 ≤ J) (hjk : J ≤ K) (hk : K < t)
    (hp : γ^(K-71)*γ₀ ≤ prob*β^(R-77)) :
    ∃ M : ℕ → ℕ → Gale.View → ℝ,
      (∑ i ∈ Ico (t-K) (t+1-J), paid A r i (t-1-i)) ≤
        (h+L) * (∑ i ∈ Ico (t-K) (t+1-J), bits A r i)
          + (K-J+1:ℕ)*fee + δ*(109*prob)

          + L * joint maskLaw A (J-72)
            (fun a => earned A r (t-K) (t+1-J) L M a.1 (Gale.view R a))
          + (potential A r (t-K)-potential A r (t+1-J)) := by
  let d (i : ℕ) := max (J-72+71) (t-1-i)
  choose M hM hV using fun i =>
    access (A:=A) (J:=J-72) (j:=d i) r (i-1) R
      (le_max_left _ _) (by unfold d; omega) hw hv
  refine ⟨M,?_⟩
  have C (i : ℕ) (hi : i ∈ Ico (t-K) (t+1-J)) :
      paid A r i (t-1-i) ≤ h*bits A r i + fee + δ*groupTail R (t-1-i)
       + L*joint maskLaw A (J-72) (fun a => stake r i L (M i (r a.1 % 2^i) (Gale.view R a)) a.1)
       + (potential A r i - potential A r (i+1)) := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have et : d i = t-1-i := max_eq_right (by omega)
    have U := hV i
    rw [et] at U
    have h0 := per_group (i:=i-1) hA r hx hw hv (by omega : 71 ≤ t-1-i) hL hs (M i) (hM i) U
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i),show i-1+2=i+1 by omega] at h0
    exact h0

  have C' := sum_le_sum C
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      ← mul_sum,← mul_sum,← mul_sum,sum_const,Nat.card_Ico,nsmul_eq_mul,
      show t+1-J-(t-K)=K-J+1 by omega,wager_sum,
      telescope (potential A r) (by omega : t-K ≤ t+1-J)] at C'
  have tail := mul_le_mul_of_nonneg_left (groupTail_sum (by omega : 73 ≤ J) hjk hk.le hp)
    (by norm_num : 0 ≤ δ)
  linarith only [C',tail]

end Twin

end Tide
#print axioms Tide.Twin.block
end CollatzLocal.TritCube.Path.Fan
end
end
