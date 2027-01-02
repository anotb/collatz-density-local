module
public import TritCubeMixBase
public import TritCubeBuyer
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive linear functional carries the two most recent predictions. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube
open Finset

set_option maxHeartbeats 1800000

abbrev Mat := Fin 8 → Fin 8 → ℝ

structure Tape where
  read : Mat → ℝ
  mono : ∀ {f g : Mat}, (∀ a b, f a b ≤ g a b) → read f ≤ read g
  add : ∀ f g : Mat, read (fun a b => f a b + g a b) = read f + read g
  scale : ∀ (c : ℝ) (f : Mat), read (fun a b => c * f a b) = c * read f

namespace Tape

def init : Tape where
  read f := f 0 0
  mono h := h 0 0
  add _ _ := rfl
  scale _ _ := rfl

theorem fee_nn (z : Fin 8) : 0 ≤ fee z := by
  unfold fee
  positivity

def step (P : Tape) (m : Mix) (s : Bool) : Tape where
  read f := P.read fun _ b => ∑ i, m.w i * fee (orient s i) * f b (orient s i)
  mono h := P.mono fun _ b => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h b _) (mul_nonneg (m.nn i) (fee_nn _))
  add f g := by simp only [mul_add,sum_add_distrib,P.add]
  scale c f := by
    simp only [mul_left_comm (m.w _ * _) c,← mul_sum,P.scale]

def norm (P : Tape) := P.read (fun _ _ => 1)

def rho (P : Tape) (u : ℕ) := P.read (fun a b => (vol a b u : ℝ))

def charge (P : Tape) (m : Mix) (s : Bool) (u : ℕ) :=
  P.read (fun a b => ∑ i, m.w i * (split a b (orient s i) u : ℝ))

theorem const (P : Tape) (c : ℝ) : P.read (fun _ _ => c) = c * P.norm := by
  simpa only [mul_one,norm] using P.scale c (fun _ _ => 1)

theorem nn (P : Tape) {f : Mat} (h : ∀ a b, 0 ≤ f a b) : 0 ≤ P.read f := by
  have h0 : P.read (fun _ _ => 0) ≤ P.read f := P.mono h
  rwa [P.const,zero_mul] at h0

theorem norm_nn (P : Tape) : 0 ≤ P.norm := P.nn fun _ _ => zero_le_one

theorem norm_step (P : Tape) (m : Mix) (s : Bool) :
    (P.step m s).norm = gain m s * P.norm := by
  simp only [norm,step,gain,mul_one]
  exact P.const _

theorem rho_nn (P : Tape) (u : ℕ) : 0 ≤ P.rho u :=
  P.nn fun _ _ => Nat.cast_nonneg _

theorem rho_bounds (P : Tape) {u : ℕ} (hu : u%3 ≠ 0) :
    minVol * P.norm ≤ P.rho u ∧ P.rho u ≤ 8 * (minVol : ℝ) * P.norm := by
  rw [← P.const, ← P.const]
  refine ⟨P.mono ?_, P.mono ?_⟩
  · intro a b
    exact_mod_cast (vol_bounds a.isLt b.isLt hu).2.1
  · intro a b
    exact_mod_cast (vol_bounds a.isLt b.isLt hu).2.2

theorem charge_nn (P : Tape) (m : Mix) (s : Bool) (u : ℕ) : 0 ≤ P.charge m s u :=
  P.nn fun _ _ => sum_nonneg fun i _ => mul_nonneg (m.nn i) (Nat.cast_nonneg _)

theorem charge_le (P : Tape) (m : Mix) (s : Bool) {u : ℕ} (hu : u%3 ≠ 0) :
    P.charge m s u ≤ P.rho u := by
  apply P.mono
  intro a b
  calc
    _ ≤ ∑ i, m.w i * (vol a b u : ℝ) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (split_le a.isLt b.isLt (orient s i).isLt hu)) (m.nn i)
    _ = _ := by rw [← sum_mul,m.one,one_mul]

theorem rho_period (P : Tape) (u : ℕ) : P.rho (u%81) = P.rho u := by
  simp only [rho,vol_period]

theorem charge_period (P : Tape) (m : Mix) (s : Bool) (u : ℕ) :
    P.charge m s (u%81) = P.charge m s u := by
  simp only [charge,split,show (u%81)%27=u%27 by omega]

#print axioms norm_step
#print axioms rho_bounds
#print axioms charge_le
end Tape
end CollatzLocal.TritCube
end
end
