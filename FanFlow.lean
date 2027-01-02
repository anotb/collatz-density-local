module
public import FanMomentBound
public import FanDecodePos
public import FanJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Reverse path probabilities from a forward tilt and a periodic density. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

structure Flow (q : Kernel) (W : ℕ → ℝ) (p : Kernel) : Prop extends Fair q where
  pos : ∀ x, x%3 ≠ 0 → 0 < W x
  probPos : ∀ x e, x%3 ≠ 0 → legal x e → 0 < p x e
  balance : ∀ x e, x%3 ≠ 0 → legal x e →
    q x e * W x = 3^(bit e) * W (move x e) * p x e

variable {q p : Kernel} {W : ℕ → ℝ} {x : ℕ} {w : List Bool}

theorem walk_unit (hx : x%3 ≠ 0) (hw : good x w) : walk x w % 3 ≠ 0 := by
  induction w generalizing x with
  | nil => exact hx
  | cons e w ih => exact ih (next_unit hx hw.1) hw.2

theorem Flow.product_pos (h : Flow q W p) (hx : x%3 ≠ 0) (hw : good x w) :
    0 < edgeProduct p x w := by
  induction w generalizing x with
  | nil => exact zero_lt_one
  | cons e w ih => exact mul_pos (h.probPos _ _ hx hw.1) (ih (next_unit hx hw.1) hw.2)

theorem Flow.path (h : Flow q W p) (hx : x%3 ≠ 0) (hw : good x w) :
    prob q x w = 3^(rank w) * (W (walk x w) / W x) * edgeProduct p x w := by
  have key : prob q x w * W x = 3^(rank w) * W (walk x w) * edgeProduct p x w := by
    induction w generalizing x with
    | nil => simp [prob,mass,walk,edgeProduct,rank]
    | cons e w ih =>
      change q x e * prob q (move x e) w * W x = _
      rw [mul_right_comm, h.balance _ _ hx hw.1, rank,pow_add,edgeProduct,walk]
      have hi := ih (next_unit hx hw.1) hw.2
      calc
        _ = (3:ℝ)^(bit e)*p x e*(prob q (move x e) w * W (move x e)) := by ring
        _ = _ := by rw [hi]; ring
  have hp := h.pos _ hx
  field_simp
  linarith only [key]

theorem lg_divide {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lg (a/b) = lg a - lg b := by rw [lg,Real.log_div ha.ne' hb.ne',sub_div]; rfl

def fee (p : Kernel) (Q : Bool → ℝ) (x : ℕ) (e : Bool) := lg (p x e / Q e)

theorem Flow.logFee (h : Flow q W p) {Q : Bool → ℝ} (hQ : ∀ e, 0 < Q e)
    (hx : x%3 ≠ 0) (hw : good x w) :
    lg (edgeProduct p x w) - lg (qprod Q w) = edgeSum (fee p Q) x w := by
  induction w generalizing x with
  | nil => simp [edgeProduct,qprod,edgeSum]
  | cons e w ih =>
    have hx' := next_unit hx hw.1
    have hp := h.probPos _ _ hx hw.1
    have hk : qprod Q (e::w) = Q e * qprod Q w := by simp [qprod]
    rw [edgeProduct, hk,lg_mul hp.ne' (h.product_pos hx' hw.2).ne',
      lg_mul (hQ e).ne' (qprod_pos hQ w).ne',edgeSum,fee,lg_divide hp (hQ e)]
    linarith only [ih hx' hw.2]

#print axioms Flow.path
#print axioms Flow.logFee
end CollatzLocal.TritCube.Path.Fan
end
end
