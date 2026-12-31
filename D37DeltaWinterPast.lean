module
public import D37DeltaWinterPulse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! When a previous cut lies high, missing the next cut forces
an excess of odd inputs at the lower end of the path. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Pulse
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LowProof
open _root_.CollatzLocal.WinterFloor (first_mark)
open _root_.CollatzLocal.ShortAge (count_le)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem halve (k y t : ℕ) :
    J (2^k*y) (k+t)=J y t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,pow_succ',mul_assoc,first_mark,tmap,
      show (2*(2^k*y))%2=0 by omega,ite_eq_left rfl,zero_add,
      show 2*(2^k*y)/2=2^k*y by omega,ih]

theorem depart {x : ℕ} (hx : Odd x) (t : ℕ) :
    J x (Ray.valuation x+t) = 1 + J (collatzAccel x) t := by
  have hv : 2^(Ray.valuation x)*collatzAccel x = 3*x+1 := two_pow_mul_collatzAccel x
  have h₀ := Nat.odd_iff.mp hx
  have h₁ := Nat.odd_iff.mp (odd_collatzAccel x)
  have hn : Ray.valuation x ≠ 0 := by
    intro he
    rw [he,pow_zero,one_mul] at hv
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hk,pow_succ',mul_assoc] at hv
  rw [hk,Nat.succ_add,first_mark,h₀,tmap,ite_eq_right (by omega),
    show (3*x+1)/2=2^k*collatzAccel x by omega,halve]

theorem spent {x h : ℕ} (hx : Odd x)
    (high : ∀ i < h, 2^16 ≤ collatzAccel^[i] x) :
    ∃ u : ℕ, h ≤ J x u ∧ 2^(u+16*h)*collatzAccel^[h] x ≤ 196609^h*x := by
  induction h generalizing x with
  | zero => exact ⟨0,Nat.zero_le _,by simp⟩
  | succ h ih =>
    have hl : 2^16 ≤ x := high 0 (Nat.succ_pos _)
    obtain ⟨u,hu,hw⟩ := ih (odd_collatzAccel x) (fun i hi => by
      rw [← Function.iterate_succ_apply]
      exact high (i+1) (Nat.succ_lt_succ hi))
    refine ⟨Ray.valuation x+u,by rw [depart hx]; omega,?_⟩
    have hv : 2^(Ray.valuation x)*collatzAccel x = 3*x+1 := two_pow_mul_collatzAccel x
    have hh : 2^(Ray.valuation x+16)*collatzAccel x ≤ 196609*x := by
      rw [pow_add,mul_comm (2^Ray.valuation x),mul_assoc,hv]
      omega
    rw [Function.iterate_succ_apply,
      show Ray.valuation x+u+16*(h+1)=Ray.valuation x+16+(u+16*h) by omega,
      pow_add,mul_assoc,pow_succ 196609,mul_assoc]
    exact (Nat.mul_le_mul_left _ hw).trans (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ hh)

theorem forced {x h s l H : ℕ} (hx : Odd x)
    (high : ∀ i < h, 2^16 ≤ collatzAccel^[i] x)
    (old : 2^l ≤ collatzAccel^[h] x) (now : x < 2^H)
    (cut : 2^H*196609^h ≤ 2^(s+l+16*h)) : h ≤ J x s := by
  obtain ⟨u,hu,hw⟩ := spent hx high
  have he : 2^(u+16*h+l) ≤ 2^(s+l+16*h) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ old).trans (hw.trans
      ((Nat.mul_le_mul_left _ now.le).trans (by rw [mul_comm];exact cut)))
  have hlu := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp he
  exact hu.trans (count_le x (by omega))

#print axioms forced
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Pulse
end
