module
public import FanTwinCold
public import FanTwinBlock
public import FanTwinWin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Extend the bound for the modified predictions while using the original prefix bound. -/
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

theorem plain (K : ℕ) (w L fee V V' : ℝ) (hA : A.Nonempty)
    (r : ℕ → ℕ) (hx : ∀ x ∈ A, x%3 ≠ 0)
    (hw : Warm) (hv : Valid) (hs : Cubic w L fee)
    (hL : 0 < L) (hj : 72 ≤ K) (hk : K < t)
    (he : V+((K-71:ℕ):ℝ)*(fee+L/2) ≤ V')
    (prev : Account A r t 71 w V) :
    Account A r t K w V' := by
  have step (i : ℕ) (hi : i ∈ Ico (t-K) (t-71)) :
      paid A r i (t-1-i) ≤ w*bits A r i + (fee+L/2) +
      (potential A r i - potential A r (i+1)) := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    exact per_plain hA r hx hw hv (by omega) (by omega) hL hs
  have hh := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,Nat.card_Ico,nsmul_eq_mul,
      show t-71-(t-K)=K-71 by omega,telescope (potential A r) (by omega : t-K ≤ t-71)] at hh
  unfold Account at prev ⊢
  rw [← sum_Ico_consecutive (fun i => paid A r i (t-1-i))
        (by omega : t-K ≤ t-71) (by omega : t-71 ≤ t),
      ← sum_Ico_consecutive (bits A r) (by omega : t-K ≤ t-71) (by omega : t-71 ≤ t)]
  linarith only [prev,he,hh]


theorem group (J K R : ℕ) (h L fee prob H C w V w' V' : ℝ)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%243 = 146)
    (hw : Warm) (hv : Valid) (hs : Cubic h L fee) (hL : 0 < L)
    (hj : 144 ≤ J) (hjk : J ≤ K) (hk : K < t)
    (hp : γ^(K-71)*γ₀ ≤ prob*β^(R-77))
    (hc : t ≤ 31000) (ht : 3^l ≤ 2^t) (hrl : R ≤ l) (hr : 605 ≤ R)
    (hpow : 2^(J-72) ≤ 3^R) (hshort : 3^R ≤ 3*2^(J-72))
    (hE : topRank (J-72) ≤ (1/100:ℝ)*β^(R-5))
    (he : h+L=w') (ha : w+L*H=w')
    (hu : V+((K-J+1:ℕ):ℝ)*fee+δ*(109*prob)+L*(C+33) ≤ V')
    (old : (∑ i ∈ Ico (t+1-J) t, charge A (code l t) i (t-1-i)) ≤
      H * (∑ i ∈ Ico (t+1-J) t, bits A (code l t) i) + C)
    (prev : Account A (code l t) t (J-1) w V) :
    Account A (code l t) t K w' V' := by
  have hy (x) (hh : x ∈ A) := mask146_unit (hx x hh)
  obtain ⟨M,hm⟩ := block (t:=t) J K R h L fee prob hA (code l t) hy hw hv hs hL hj hjk hk hp

  have recFee := mul_le_mul_of_nonneg_left
    (recover (lo:=t-K) hA hx hw hj (by omega) hc ht hrl hr hpow hshort hE L M) hL.le
  have bill := mul_le_mul_of_nonneg_left old hL.le
  unfold total at recFee
  unfold Account at prev ⊢
  rw [show t-(J-1)=t+1-J by omega] at prev
  rw [← sum_Ico_consecutive (fun i => paid A (code l t) i (t-1-i))
        (by omega : t-K ≤ t+1-J) (by omega : t+1-J ≤ t),
      ← sum_Ico_consecutive (bits A (code l t))
        (by omega : t-K ≤ t+1-J) (by omega : t+1-J ≤ t),
      mul_add w',← ha]
  rw [he,← ha] at hm
  linarith only [hm,recFee,bill,prev,hu]

theorem finish (hA : A.Nonempty) (r : ℕ → ℕ) (hx : ∀ x ∈ A, x%3 ≠ 0)
    (hw : Warm) (ht : 72 ≤ t) {w V U : ℝ}
    (hs : 0 ≤ w) (he : V+14/3000+9/100 ≤ U) (hp : Account A r t (t-1) w V) :
    paidAll A r t ≤ w * (∑ i ∈ range t, bits A r i) + U := by
  have z := charge_zero (j:=t-1) hA r hx hw (by omega)
  unfold Account at hp
  rw [show t-(t-1)=1 by omega] at hp
  have eq (f : ℕ → ℝ) : (∑ i ∈ range t, f i) = f 0 + ∑ i ∈ Ico 1 t, f i := by
    have h₀ : Ico 0 t = range t := by ext; simp
    rw [← h₀,← sum_Ico_consecutive f (by decide : 0≤1) (by omega : 1 ≤ t)]
    simp

  rw [paidAll,eq,eq (bits A r),Nat.sub_zero]
  linarith only [z,hp,he,(potential_bounds hA r 1).2,mul_nonneg hs (bits_nonneg A r 0)]

end Twin

end Tide
#print axioms Tide.Twin.group
#print axioms Tide.Twin.plain
#print axioms Tide.Twin.finish
end CollatzLocal.TritCube.Path.Fan
end
end
