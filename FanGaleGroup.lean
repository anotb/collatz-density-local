module
public import FanGaleBlock
public import FanGaleRecover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A group of predictors with a shared ternary observation. The earlier budget is multiplied by 1+L. -/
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

theorem group (J K R : ℕ) (h L w fee prob C : ℝ)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%243 = 146)
    (warm : ∀ j x : ℕ, 71 ≤ j → x%3 ≠ 0 →
      Box j x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500))
    (hs : Scalar.Holds (13369/200000) (189660991/60000000000)
      (979/600000) (1039/100000) h L fee)
    (hL : 0 < L) (hj : 144 ≤ J) (hjk : J ≤ K) (hk : K ≤ t)
    (hp : γ^(K-71)*γ₀ ≤ prob*β^(R-77))
    (hc : t ≤ 31000) (ht : 3^l ≤ 2^t) (hrl : R ≤ l) (hr : 605 ≤ R)
    (hpow : 2^(J-72) ≤ 3^R) (hshort : 3^R ≤ 3*2^(J-72))
    (hE : topRank (J-72) ≤ (1/100:ℝ)*β^(R-5))
    (he : h+L=(1+L)*w)
    (prev : (∑ i ∈ Ico (t+1-J) t, charge A (code l t) i (t-1-i)) ≤
      w * (∑ i ∈ Ico (t+1-J) t, bits A (code l t) i) + C) :
    (∑ i ∈ Ico (t-K) t, charge A (code l t) i (t-1-i)) ≤
      (h+L) * (∑ i ∈ Ico (t-K) t, bits A (code l t) i) +
        ((1+L)*C+((K-J+1:ℕ):ℝ)*fee+δ*γ₀*(109*prob)+L*33) := by
  have hu (x) (h : x ∈ A) := mask146_unit (hx x h)
  obtain ⟨M,hm⟩ := block (t:=t) J K R h L fee prob hA (code l t) hu
    warm hs hL (by omega) hjk hk hp
  have recFee := mul_le_mul_of_nonneg_left
    (recover (lo:=t-K) hA hx warm hj (by omega) hc ht hrl hr hpow hshort hE L M) hL.le
  have pre := mul_le_mul_of_nonneg_left prev
    (by linarith : 0 ≤ 1+L)
  unfold total at recFee hm
  rw [← sum_Ico_consecutive (fun i => charge A (code l t) i (t-1-i))
        (by omega : t-K ≤ t+1-J) (by omega : t+1-J ≤ t),
      ← sum_Ico_consecutive (bits A (code l t))
        (by omega : t-K ≤ t+1-J) (by omega : t+1-J ≤ t),
      mul_add (h+L),he] 
  rw [he] at hm
  linarith only [hm,pre,recFee]

end Gale

end Tide
#print axioms Tide.Gale.group
end CollatzLocal.TritCube.Path.Fan
end
end
