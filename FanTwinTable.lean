module
public import FanTwinMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transfer to a finite envelope over clock and parity, maximizing unknown trits on each marked move. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

open Jet.High

abbrev Table := ℕ → Bool → ℕ → ℕ

def advance (d : ℕ) (F : Table) (t : ℕ) (flip : Bool) (x : ℕ) :=
  let h := F t flip (2*x % 3^d)
  if x%9 = 2 ∨ x%9 = 8 then
      numerator (Tide.Pack.share (x%243)) h
        (Tide.Pack.lifts d (F t (!flip)) ((2*x-1)/3 % 3^(d-1))) / 1073741824
  else h

theorem from_table {d : ℕ} (hd : 6≤d) (F : Table) (f g : Probe) (a b : ℝ)
    (start : ∀ fl x, x%3≠0 → directed f g a b 0 fl x ≤ (F 0 fl (x%3^d):ℝ))
    (step : ∀ t fl x, F (t+1) fl x = advance d F t fl x)
    (size : ∀ t fl x, F t fl x ≤ 1073741824 + 3*t)
    (t : ℕ) (flip : Bool) (x : ℕ) (ht : t ≤ 71) (hx : x%3≠0) :
    directed f g a b t flip x ≤ (F t flip (x%3^d):ℝ) := by
  induction t generalizing x flip with
  | zero => exact start flip x hx
  | succ t ih =>
    let fav := F t (!flip)
    let y := x%3^d
    let u := F t flip (2*y%3^d)
    let z := (2*y-1)/3%3^(d-1)
    let v := Tide.Pack.lifts d fav z
    have hf (j : Bool) (i : ℕ) : F t j i≤6442450944 := (size t j i).trans (by omega)
    have hv : v≤6442450944 := max_le (hf _ _) (max_le (hf _ _) (hf _ _))
    rw [directed_step,mix2]
    have h0 : directed f g a b t flip (move x false) ≤ (u:ℝ) := by
      have he := ih flip _ (by omega) (next_unit hx (Or.inl rfl : legal x false))
      simp only [move,Bool.false_eq_true,↓reduceIte] at he
      dsimp only [u,y]
      rw [Nat.mul_mod_mod]
      exact he
    have h1 : maskLaw x true * directed f g a b t (!flip) (move x true) ≤ maskLaw x true * v := by
      rcases (maskFair.nn x true).eq_or_lt with he|hp
      · rw [←he,zero_mul,zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      have he := ih (!flip) _ (by omega) (next_unit hx (maskFair.action x true hp))
      have hm := Tide.Pack.lift_covers hd fav (move x true)
      rw [Tide.Pack.move_mark hd hx] at hm
      exact he.trans (Nat.cast_le.mpr hm)
    refine (add_le_add (mul_le_mul_of_nonneg_left h0 (maskFair.nn x false)) h1).trans ?_
    have hvd : 243 ∣ 3^d := pow_dvd_pow 3 (by omega : 5≤d)
    rw [←maskLaw_mod_of_dvd hvd x false,←maskLaw_mod_of_dvd hvd x true,step,advance]
    exact Tide.Pack.scalar_step u v y (Tide.Pack.unit_mod hd hx) (hf _ _) hv


end Twin

end Tide
#print axioms Tide.Twin.from_table
end CollatzLocal.TritCube.Path.Fan
end
end
