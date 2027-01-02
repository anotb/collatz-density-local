module
public import FanTwinRecoverStake
import all FanGaleMarket
import all FanBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the value of prefix-dependent bets from the original logarithmic
charge on the later history. No decoder rebate is subtracted there. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset Forecast
set_option maxHeartbeats 1850000

theorem market {A : Finset ℕ} {lo hi b J R l : ℕ} (hA : A.Nonempty)
    (hr : ∀ x ∈ A, code l (b+J) x < 2^(b+J))
    (hx : ∀ x ∈ A, x%3 ≠ 0) (hj : 2^J ≤ 3^R) (hl : R ≤ l) (hh : hi ≤ b)
    (L : ℝ) (M : ℕ → ℕ → Gale.View → ℝ) :
    (∑ a ∈ live l J A maskLaw, Gale.ticket A (code l (b+J)) b J R a *
      Real.exp (earned A (code l (b+J)) lo hi L M a.1 (Gale.view R a))) ≤ 1 := by
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  refine Gale.uniform (fun a => rank a.2) (Nat.succ_pos J) ?_ ?_
  · intro a ha
    exact Nat.lt_succ_of_le ((Gale.rank_cap _).trans_eq (live_good maskFair ha).2.2)
  intro k T hT hk
  rw [Nat.cast_succ]
  refine Gale.uniform (fun a => (Gale.view R a).2)
    (show 0 < 3^Gale.level R k from Nat.pow_pos (by decide)) ?_ ?_
  · intro a ha
    simp only [Gale.view,hk a ha]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  intro z U hU hz
  rw [Nat.cast_pow,Nat.cast_ofNat]
  let r := code l (b+J)
  refine Fan.group (Gale.lap r b R) Roll.turnPrior_valid.bound (by positivity) ?_
  intro c V hV ht
  have hview (a : Item) (ha : a ∈ V) : Gale.view R a = (k,z) :=
    Prod.ext (hk a (hU (hV ha))) (hz a (hV ha))
  let u (x : ℕ) := Real.exp (earned A r lo hi L M x (k,z))
  have bound : (∑ a ∈ V, Read.amount A r b J a * u a.1) ≤ A.card := by
    refine le_trans (Gale.prefix_sum (k:=k) (z:=z) (c:=c) hr hx hj hl ?_ u
      (fun _ => (Real.exp_pos _).le) ?_) (earned_bound L M A r lo hi (k,z))
    · intro a ha
      obtain ⟨ha',hw⟩ := live_good maskFair (hT (hU (hV ha)))
      exact ⟨ha',hw,hview a ha,ht a ha⟩
    · intro x y he
      exact congrArg Real.exp (earned_const L M A r (k,z) hh he)
  let D := 1 / ((J:ℝ)+1) / (3:ℝ)^Gale.level R k * Roll.turnPrior c
  calc
    _ = D * ((∑ a ∈ V, Read.amount A r b J a * u a.1) / A.card) := by
      rw [div_eq_mul_inv,sum_mul,mul_sum]
      refine sum_congr rfl fun a ha => ?_
      change Gale.ticket A r b J R a * Real.exp (earned A r lo hi L M a.1 (Gale.view R a)) = _
      rw [Gale.ticket,ht a ha,hview a ha,hk a (hU (hV ha))]
      unfold D u
      ring
    _ ≤ D := by
      have := Roll.turnPrior_valid.pos c
      exact mul_le_of_le_one_right (by unfold D; positivity) ((div_le_one hcard).mpr bound)


variable {A : Finset ℕ} {l t : ℕ}
local notation "β" => (329/320:ℝ)

theorem recover {J R lo : ℕ} (hA : A.Nonempty)
    (hx : ∀ x ∈ A, x%243 = 146)
    (warm : ∀ j x : ℕ, 71 ≤ j → x%3 ≠ 0 →
      Box j x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500))
    (hj : 144 ≤ J) (hjt : J ≤ t)
    (hc : t ≤ 31000) (ht : 3^l ≤ 2^t) (hrl : R ≤ l) (hr : 605 ≤ R)
    (hpow : 2^(J-72) ≤ 3^R) (hshort : 3^R ≤ 3*2^(J-72))
    (hE : topRank (J-72) ≤ (1/100:ℝ)*β^(R-5))
    (L : ℝ) (M : ℕ → ℕ → Gale.View → ℝ) :
    joint maskLaw A (J-72) (fun a =>
      earned A (code l t) lo (t+1-J) L M a.1 (Gale.view R a)) ≤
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
  have hh := (Gale.earned_le hA uu _ hm).trans
    (Gale.bill hA hx _ hpow hshort (by omega) hE hr)
  rw [Gale.history_eq A _ _ _ uu,eu] at hh
  have hmin := sum_le_sum (s:=Ico (t+1-J) b) (fun i hi =>
    Gale.charge_floor (j:=t-1-i) hA (code l t) i uu
      (fun x hx' => warm _ _ (by have := (mem_Ico.mp hi).2; omega) (uu x hx')))
  rw [sum_const,Nat.card_Ico,show b-(t+1-J)=71 by omega,nsmul_eq_mul] at hmin
  unfold total
  unfold Gale.total at hh
  rw [← sum_Ico_consecutive (fun i => charge A (code l t) i (t-1-i)) hed (by omega)]
  linarith only [hh,hmin,Real.log_two_lt_d9]

#print axioms market
#print axioms recover
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
