module
public import FanGaleFloor
public import FanGaleHistory
public import FanGaleMarket
public import FanGaleKL
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An observation on a later group is paid for by an earlier logarithmic charge. -/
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

theorem recover {J R lo : ℕ} (hA : A.Nonempty)
    (hx : ∀ x ∈ A, x%243 = 146)
    (warm : ∀ j x : ℕ, 71 ≤ j → x%3 ≠ 0 →
      Box j x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500))
    (hj : 144 ≤ J) (hjt : J ≤ t)
    (hc : t ≤ 31000) (ht : 3^l ≤ 2^t) (hrl : R ≤ l) (hr : 605 ≤ R)
    (hpow : 2^(J-72) ≤ 3^R) (hshort : 3^R ≤ 3*2^(J-72))
    (hE : topRank (J-72) ≤ (1/100:ℝ)*β^(R-5))
    (L : ℝ) (M : ℕ → View → ℝ) :
    joint maskLaw A (J-72) (fun a =>
      earned A (code l t) lo (t+1-J) L M a.1 (view R a)) ≤
      total A (code l t) (t+1-J) t t + 33 := by
  let b := t-(J-72)
  have eu : b+(J-72)=t := by unfold b; omega
  have uu (x) (h : x ∈ A) := mask146_unit (hx x h)
  have hed : t+1-J ≤ b := by unfold b; omega
  have cr (x) (_ : x ∈ A) : code l (b+(J-72)) x < 2^(b+(J-72)) := by
    rw [eu]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity : 0 < 3^l)) ht
  have hm := market (lo:=lo) hA cr uu hpow hrl hed L M
  rw [eu] at hm
  have hh := (earned_le hA uu _ hm).trans
    (bill hA hx _ hpow hshort (by omega) hE hr)
  rw [history_eq A _ _ _ uu,eu] at hh
  have hmin := sum_le_sum (s:=Ico (t+1-J) b) (fun i hi =>
    charge_floor (j:=t-1-i) hA (code l t) i uu
      (fun x hx' => warm _ _ (by have := (mem_Ico.mp hi).2; omega) (uu x hx')))
  rw [sum_const,Nat.card_Ico,show b-(t+1-J)=71 by omega,nsmul_eq_mul] at hmin
  unfold total at *
  rw [← sum_Ico_consecutive (fun i => charge A (code l t) i (t-1-i)) hed (by omega)]
  linarith only [hh,hmin,Real.log_two_lt_d9]

end Gale

end Tide
#print axioms Tide.Gale.recover
end CollatzLocal.TritCube.Path.Fan
end
end
