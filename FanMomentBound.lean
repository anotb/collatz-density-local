module
public import FanMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Potential bounds for finite inverse paths. Only supported actions
from units need a comparison. The additive costs may have either sign. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset

set_option maxHeartbeats 2000000

private theorem affine_mean {q : Kernel} (h : Fair q) (x t : ℕ) (a b : ℝ)
    (F G : List Bool → ℝ)
    (rule : ∀ w ∈ words t, good x w → F w ≤ a + b * G w) :
    mean q x t F ≤ a + b * mean q x t G := by
  calc
    _ ≤ ∑ w ∈ words t, prob q x w * (a + b * G w) := by
      refine sum_le_sum ?_
      intro w hw
      rcases (prob_nn h x w).eq_or_lt with hz|hp
      · rw [← hz,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (rule w hw (prob_good h x w hp)) hp.le
    _ = a * mean q x t (fun _ => 1) + b * mean q x t G := by
      rw [mean,mean,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun _ _ => ?_
      ring
    _ = _ := by rw [mean_one h,mul_one]

/-- A time-dependent expectation bound obtained from one affine row at each unit.
The recursion need only hold for legal suffixes of the specified length. -/
theorem mean_affine_le {q : Kernel} (h : Fair q)
    (F : ℕ → ℕ → List Bool → ℝ) (V : ℕ → ℕ → ℝ) (c d : Kernel)
    (nn : ∀ x e, x%3 ≠ 0 → 0 < q x e → 0 ≤ d x e)
    (base : ∀ x, x%3 ≠ 0 → F x 0 [] ≤ V x 0)
    (step : ∀ x t e, x%3 ≠ 0 → 0 < q x e → ∀ w ∈ words t, good (move x e) w →
      F x (t+1) (e::w) ≤ c x e + d x e * F (move x e) t w)
    (row : ∀ x t, x%3 ≠ 0 →
      q x false * (c x false + d x false * V (move x false) t) +
      q x true * (c x true + d x true * V (move x true) t) ≤ V x (t+1))
    (x t : ℕ) (hx : x%3 ≠ 0) : mean q x t (F x t) ≤ V x t := by
  induction t generalizing x with
  | zero => simpa [mean,words,prob,mass] using base x hx
  | succ t ih =>
    have branch (e : Bool) :
        q x e * mean q (move x e) t (fun w => F x (t+1) (e::w)) ≤
        q x e * (c x e + d x e * V (move x e) t) := by
      rcases (h.nn x e).eq_or_lt with hz|hp
      · rw [← hz,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ hp.le
      have hm := ih _ (next_unit hx (h.action x e hp))
      exact (affine_mean h _ _ _ _ _ _ (step x t e hx hp)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hm (nn x e hx hp)) _)
    rw [mean_step]
    exact (add_le_add (branch false) (branch true)).trans (row x t hx)

/-- The first argument of the factor is the site before choosing the move. -/
def edgeProduct (f : Kernel) (x : ℕ) : List Bool → ℝ
  | [] => 1
  | e::w => f x e * edgeProduct f (move x e) w

def edgeSum (c : Kernel) (x : ℕ) : List Bool → ℝ
  | [] => 0
  | e::w => c x e + edgeSum c (move x e) w

theorem mean_product_le {q : Kernel} (h : Fair q)
    (f : Kernel) (V : ℕ → ℝ) (L r : ℝ) (hL : 0 < L) (hr : 0 ≤ r)
    (lo : ∀ x, x%3 ≠ 0 → L ≤ V x)
    (nn : ∀ x e, x%3 ≠ 0 → 0 < q x e → 0 ≤ f x e)
    (row : ∀ x, x%3 ≠ 0 →
      q x false * (f x false * V (move x false)) +
      q x true * (f x true * V (move x true)) ≤ r * V x)
    (x t : ℕ) (hx : x%3 ≠ 0) :
    mean q x t (edgeProduct f x) ≤ r^t * V x / L := by
  have hb := mean_affine_le h (fun u _ w => edgeProduct f u w * L)
    (fun u n => r^n * V u) (fun _ _ => 0) f nn
    (by intro u hu; simpa [edgeProduct] using lo u hu)
    (by
      intro u n e _ _ w _ _
      rw [edgeProduct,zero_add,mul_assoc])
    (by
      intro u n hu
      simp only [zero_add]
      calc
        _ = r^n * (q u false * (f u false * V (move u false)) +
                    q u true * (f u true * V (move u true))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (row u hu) (pow_nonneg hr n)
        _ = _ := by ring)
    x t hx
  apply (le_div_iff₀ hL).mpr
  unfold mean at hb ⊢
  rw [sum_mul]
  simpa only [mul_assoc] using hb

theorem mean_rank_le {q : Kernel} (h : Fair q)
    (A : ℝ) (V : ℕ → ℝ) (L r : ℝ) (hA : 0 ≤ A) (hL : 0 < L) (hr : 0 ≤ r)
    (lo : ∀ x, x%3 ≠ 0 → L ≤ V x)
    (row : ∀ x, x%3 ≠ 0 →
      q x false * V (2*x) + q x true * (A * V (move x true)) ≤ r * V x)
    (x t : ℕ) (hx : x%3 ≠ 0) :
    mean q x t (fun w => A^rank w) ≤ r^t * V x / L := by
  let f : Kernel := fun _ e => A^bit e
  have eq (u : ℕ) (w : List Bool) : edgeProduct f u w = A^rank w := by
    induction w generalizing u with
    | nil => rw [edgeProduct,rank,pow_zero]
    | cons e w ih => rw [edgeProduct,rank,pow_add,ih]
  have hb := mean_product_le h f V L r hL hr lo
    (fun _ e _ _ => pow_nonneg hA (bit e))
    (by
      intro u hu
      simpa [f,bit,move] using row u hu) x t hx
  simpa only [mean,eq] using hb

theorem mean_additive_le {q : Kernel} (h : Fair q)
    (c : Kernel) (V : ℕ → ℝ) (L a : ℝ)
    (lo : ∀ x, x%3 ≠ 0 → L ≤ V x)
    (row : ∀ x, x%3 ≠ 0 →
      q x false * (c x false + V (move x false)) +
      q x true * (c x true + V (move x true)) ≤ a + V x)
    (x t : ℕ) (hx : x%3 ≠ 0) :
    mean q x t (edgeSum c x) ≤ t*a + V x - L := by
  refine mean_affine_le h (fun u _ => edgeSum c u) (fun u n => (n:ℝ)*a + V u - L)
    c (fun _ _ => 1) (fun _ _ _ _ => zero_le_one) ?_ ?_ ?_ x t hx
  · intro u hu
    simpa [edgeSum] using sub_nonneg.mpr (lo u hu)
  · intro u n e _ _ w _ _
    rw [edgeSum,one_mul]
  · intro u n hu
    have he : (q u false + q u true) * ((n:ℝ)*a-L) = (n:ℝ)*a-L := by
      rw [h.total,one_mul]
    push_cast
    linarith only [row u hu,he]

/-- The normalized numerator has one-step update (e+3^e S')/2. -/
theorem mean_num_le {q : Kernel} (h : Fair q) (V : ℕ → ℝ)
    (nn : ∀ x, x%3 ≠ 0 → 0 ≤ V x)
    (row : ∀ x, x%3 ≠ 0 →
      q x false * (V (2*x)/2) + q x true * (1/2 + 3*V (move x true)/2) ≤ V x)
    (x t : ℕ) (hx : x%3 ≠ 0) :
    mean q x t (fun w => (num w : ℝ)/2^t) ≤ V x := by
  refine mean_affine_le h (fun _ n w => (num w : ℝ)/2^n) (fun u _ => V u)
    (fun _ e => if e then 1/2 else 0) (fun _ e => if e then 3/2 else 1/2)
    ?_ ?_ ?_ ?_ x t hx
  · intro u e _ _
    cases e <;> norm_num
  · intro u hu
    simpa [num] using nn u hu
  · intro u n e _ _ w hw _
    have hl := (mem_words n w).mp hw
    refine le_of_eq ?_
    cases e <;> simp [num,bit,hl,pow_succ] <;> field_simp
  · intro u n hu
    refine le_trans (le_of_eq ?_) (row u hu)
    simp [move]
    ring

#print axioms mean_affine_le
#print axioms mean_product_le
#print axioms mean_rank_le
#print axioms mean_additive_le
#print axioms mean_num_le
end CollatzLocal.TritCube.Path.Fan
end
end
