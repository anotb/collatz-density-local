module
public import FanChainDefs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reading the entropy and credit bands in reverse order

Startup pays the high digits, then forecast increments pay the
intermediate digits. The remaining digit is charged separately. All
interior credits occur once with each sign.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Predict
set_option maxHeartbeats 1200000

variable {A : Finset ℕ} {r : ℕ → ℕ} {Q : Bool → ℝ}
  {i p l t : ℕ} {q : Kernel}

private theorem windows (f : ℕ → ℝ) (ht : 92 < t) :
    (∑ j ∈ range 92, f (t-(j+1))) +
    (∑ j ∈ range (t-93), f (t-(94+j)+1)) = (∑ i ∈ range t, f i) - f 0 := by
  have hu : (∑ j ∈ range 92, f (t-(j+1))) = ∑ i ∈ range 92, f (t-92+i) := by
    refine Eq.trans ?_ (sum_range_reflect (fun i => f (t-92+i)) 92)
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    exact congrArg f (by omega)
  have hv : (∑ j ∈ range (t-93), f (t-(94+j)+1)) = ∑ i ∈ range (t-93), f (1+i) := by
    refine Eq.trans ?_ (sum_range_reflect (fun i => f (1+i)) (t-93))
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    exact congrArg f (by omega)
  have hx := sum_range_add f (t-92) 92
  rw [show t-92+92 = t by omega] at hx
  have hy := sum_range_add f 1 (t-93)
  rw [show 1+(t-93) = t-92 by omega,sum_range_one] at hy
  rw [hu,hv,hx,hy]
  ring

private theorem cancel (f : ℕ → ℝ) (t : ℕ) :
    (∑ j ∈ range (t-93), (f (t-(94+j)) - f (t-(94+j)+1))) = f 0 - f (t-93) := by
  refine Eq.trans ?_ (sum_range_sub' f (t-93))
  refine Eq.trans ?_ (sum_range_reflect (fun i => f i - f (i+1)) (t-93))
  refine sum_congr rfl ?_
  intro j _
  rw [show t-(94+j) = t-93-1-j by omega]

private theorem jadd (q : Kernel) (A : Finset ℕ) (t : ℕ) (f g : Item → ℝ) :
    joint q A t (fun a => f a + g a) = joint q A t f + joint q A t g := by
  simp only [joint,avg,mean,mul_add,sum_add_distrib,add_div]

private theorem jsum (q : Kernel) (A : Finset ℕ) (t : ℕ) (f : ℕ → Item → ℝ) (n : ℕ) :
    joint q A t (fun a => ∑ j ∈ range n, f j a) = ∑ j ∈ range n, joint q A t (f j) := by
  induction n with
  | zero => simp [joint,avg,mean]
  | succ n ih =>
    simp only [sum_range_succ]
    rw [jadd,ih]

theorem reader_sum (q : Kernel) (A : Finset ℕ) (l t : ℕ) (Q : Bool → ℝ) :
    joint q A t (reader l t A Q 92) =
      (∑ j ∈ range 92, joint q A t (single A (code l t) Q t (j+1))) +
      joint q A t (single A (code l t) Q t t) +
      ∑ j ∈ range (t-93), joint q A t (increment A (code l t) Q t (94+j)) := by
  let u := single A (code l t) Q t
  let v := increment A (code l t) Q t
  change joint q A t (fun a => (∑ j ∈ range 92, u (j+1) a) + u t a +
      ∑ j ∈ range (t-93), v (94+j) a) = _
  rw [jadd,jadd, jsum q A t (fun j => u (j+1)), jsum q A t (fun j => v (94+j))]

/-- Per-date hypotheses for a 92-letter startup. The date arguments
are one-based. The bias errors in the finite startup sum are zero-based. -/
structure Rates (q : Kernel) (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ)
    (t : ℕ) (δ : ℕ → ℝ) : Prop where
  errors : (∑ j ∈ range 92, δ j) ≤ 4.85
  start : ∀ j : ℕ, 1 ≤ j → j ≤ 92 →
    joint q A t (single A r Q t j) * Real.log 2 ≤
      0.42 * bits A r (t-j) + 0.012 + 1.73 * δ (j-1)
  last : joint q A t (single A r Q t t) ≤ 0.8
  pair : ∀ j : ℕ, 94 ≤ j → j ≤ t →
    joint q A t (increment A r Q t j) * Real.log 2 ≤
      0.42 * bits A r (t-j+1) + (creditBit A r (t-j) - creditBit A r (t-j+1)) + 0.00014

variable {δ : ℕ → ℝ}

private theorem initial (h : Rates q A r Q t δ) :
    (∑ j ∈ range 92, joint q A t (single A r Q t (j+1))) * Real.log 2 ≤
      0.42 * (∑ j ∈ range 92, bits A r (t-(j+1))) + 0.012*92 + 1.73*4.85 := by
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ range 92, (0.42 * bits A r (t-(j+1)) + 0.012 + 1.73 * δ j) := by
      refine sum_le_sum ?_
      intro j hj
      exact h.start (j+1) (Nat.succ_pos _) (mem_range.mp hj)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,card_range]
      push_cast
      linarith only [h.errors]

private theorem middle (h : Rates q A r Q t δ) (hA : A.Nonempty) :
    (∑ j ∈ range (t-93), joint q A t (increment A r Q t (94+j))) * Real.log 2 ≤
      0.42 * (∑ j ∈ range (t-93), bits A r (t-(94+j)+1)) + 0.0304 + 0.00014*t := by
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ range (t-93), (0.42 * bits A r (t-(94+j)+1) +
        (creditBit A r (t-(94+j)) - creditBit A r (t-(94+j)+1)) + 0.00014) := by
      refine sum_le_sum ?_
      intro j hj
      have := mem_range.mp hj
      exact h.pair (94+j) (by omega) (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,cancel,sum_const,nsmul_eq_mul,card_range]
      have hc : ((t-93:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le t 93
      linarith only [hc,creditBit_le hA r 0,creditBit_nonneg A r (t-93)]

theorem reader_nats (h : Rates q A (code l t) Q t δ) (hA : A.Nonempty) (ht : 92 < t) :
    joint q A t (reader l t A Q 92) * Real.log 2 ≤
      0.42 * (∑ i ∈ range t, bits A (code l t) i) + 0.8 * Real.log 2 +
        (1.73*4.85 + 0.012*92 + 0.0304 + 0.00014*t) := by
  have hl := mul_le_mul_of_nonneg_right h.last (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [reader_sum,add_mul,add_mul]
  linarith only [initial h, middle h hA, hl, windows (bits A (code l t)) ht,
    bits_nonneg A (code l t) 0]

#print axioms reader_sum
#print axioms reader_nats
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
