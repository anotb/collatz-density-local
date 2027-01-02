module
public import FanGaleAccess
public import FanGaleScalar
public import FanGaleReturn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use one and the same intermediate observation throughout a block. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Gale
open Forecast

variable {A : Finset ℕ} {l t : ℕ}
local notation "δ" => (1039/100000:ℝ)
local notation "ρ" => (65305/500000:ℝ)
local notation "γ" => (1009290063/1000000000:ℝ)
local notation "γ₀" => (1159748718/1000000000:ℝ)
local notation "β" => (329/320:ℝ)

theorem block (J K R : ℕ) (h L fee prob : ℝ)
    (hA : A.Nonempty) (r : ℕ → ℕ) (hx : ∀ x ∈ A, x%3 ≠ 0)
    (warm : ∀ j x : ℕ, 71 ≤ j → x%3 ≠ 0 →
      Box j x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500))
    (hs : Scalar.Holds (13369/200000) (189660991/60000000000)
      (979/600000) (1039/100000) h L fee)
    (hL : 0 < L) (hj : 73 ≤ J) (hjk : J ≤ K) (hk : K ≤ t)
    (hp : γ^(K-71)*γ₀ ≤ prob*β^(R-77)) :
    ∃ M : ℕ → View → ℝ,
      total A r (t-K) (t+1-J) t ≤
        (h+L) * (∑ i ∈ Ico (t-K) (t+1-J), bits A r i)
          + (K-J+1:ℕ) * fee + δ * γ₀ * (109*prob)
          + L * joint maskLaw A (J-72)
            (fun a => earned A r (t-K) (t+1-J) L M a.1 (view R a)) := by
  have hb (j y : ℕ) (hj : 71 ≤ j) (hy : y%3 ≠ 0) : |moment 1 j y-ρ| ≤ δ := by
    have bot := warm j y hj hy
    exact abs_le.mpr ⟨by linarith only [bot.nfirst],by linarith only [bot.first]⟩
  let d (i : ℕ) := max (J-72+71) (t-1-i)
  choose M hM hV using fun i =>
     access (J:=J-72) (j:=d i) (le_max_left _ _) hb R
  refine ⟨M,?_⟩
  have C (i : ℕ) (hi : i ∈ Ico (t-K) (t+1-J)) :
      charge A r i (t-1-i) ≤ h*bits A r i + fee + δ*γ₀*groupTail R (t-1-i)
       + L*joint maskLaw A (J-72) (fun a => stake A r i L (M i (view R a)) a.1) := by
    obtain ⟨_,hr⟩ := mem_Ico.mp hi
    have et : d i = t-1-i := max_eq_right (by omega)
    have U := hV i
    rw [et] at U
    exact charge_stake hA r hx (fun x hs' => warm _ _ (by omega) (hx x hs'))
      hs hL (hM i) (mul_nonneg (by norm_num) (groupTail_nonneg _ _)) (fun x hz => U x (hx x hz))
  have C' := sum_le_sum C
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
      sum_const,Nat.card_Ico,nsmul_eq_mul,show t+1-J-(t-K)=K-J+1 by omega,
      wager_sum] at C'
  have tail := mul_le_mul_of_nonneg_left (groupTail_sum hj hjk hk hp)
    (by norm_num : 0 ≤ δ * γ₀)
  unfold total
  linarith only [C',tail]

end Gale

end Tide
#print axioms Tide.Gale.block
end CollatzLocal.TritCube.Path.Fan
end
end
