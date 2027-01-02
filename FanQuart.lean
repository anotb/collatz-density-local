module
public import FanExpectation
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Logarithmic displacement from a fourth-root comparison.
Writing the upper envelope as 0.599 + K v shares the additive error
between the marked and unmarked moves. This needs only a reverse law. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Quart
open Finset

set_option maxHeartbeats 1800000

variable {q : Kernel} {v : ℕ → ℝ} {K ρ : ℝ}

def ScaledRow (q : Kernel) (v : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∀ x, x%3 ≠ 0 →
    q x false * (0.84090 * v (2*x)) + q x true * (1.10669 * v (move x true)) ≤ ρ * v x

def Row (q : Kernel) (v : ℕ → ℝ) := ScaledRow q v 0.96


def fourth (z : ℝ) := Real.sqrt (Real.sqrt z)

theorem fourth_pow {z : ℝ} (hz : 0 ≤ z) : fourth z ^ 4 = z := by
  rw [fourth,show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt hz]

private theorem fourth_le {z y : ℝ} (hy : 0 ≤ y) (h : z ≤ y^4) : fourth z ≤ y := by
  rw [fourth,Real.sqrt_le_left hy,Real.sqrt_le_left (sq_nonneg _),← pow_mul]
  exact h

private theorem skip {s : ℝ} (hs : 0 ≤ s) :
    fourth (1+s/2) ≤ 0.15910 + 0.84090 * fourth (1+s) := by
  have h₁ : 1 ≤ fourth (1+s) := by
    simpa [fourth] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (show 1 ≤ 1+s by linarith))
  have h₂ := fourth_pow (show 0 ≤ 1+s by positivity)
  have hu := sub_nonneg.mpr h₁
  apply fourth_le (by unfold fourth; positivity)
  linarith only [h₁,h₂,pow_nonneg hu 2,pow_nonneg hu 3,pow_nonneg hu 4]

private theorem mark {s : ℝ} (hs : 0 ≤ s) :
    fourth (1+(1/2+3*s/2)) ≤ 1.10669 * fourth (1+s) := by
  apply fourth_le (by unfold fourth; positivity)
  rw [mul_pow,fourth_pow (show 0 ≤ 1+s by positivity)]
  linarith only [hs]

private theorem next (n : ℕ) (e : Bool) (w : List Bool) (hw : w ∈ words n) :
    fourth (1+(num (e::w) : ℝ)/2^(n+1)) ≤
      (if e then 0 else 0.15910) + (if e then 1.10669 else 0.84090) *
        fourth (1+(num w : ℝ)/2^n) := by
  have hl := (mem_words n w).mp hw
  have hn : 0 ≤ (num w : ℝ)/2^n := by positivity
  cases e with
  | false =>
    have he : (num (false::w) : ℝ)/2^(n+1) = ((num w : ℝ)/2^n)/2 := by
      simp [num,bit,pow_succ]
      field_simp
    rw [he]
    exact skip hn
  | true =>
    have he : (num (true::w) : ℝ)/2^(n+1) = 1/2+3*((num w : ℝ)/2^n)/2 := by
      simp [num,bit,hl,pow_succ]
      field_simp
    rw [he]
    simpa only [↓reduceIte,zero_add] using mark hn

theorem mean_quart_scaled (h : Fair q) (lo : ∀ x, x%3 ≠ 0 → 1 ≤ v x)
    (row : ScaledRow q v ρ) (hK : 0.401 ≤ K) (hρ : 0.06391 ≤ K*(1-ρ))
    (x t : ℕ) (hx : x%3 ≠ 0) :
    mean q x t (fun w => fourth (1+(num w : ℝ)/2^t)) ≤ 0.599 + K*v x := by
  have hk : 0 ≤ K := by linarith only [hK]
  refine mean_affine_le h (fun _ n w => fourth (1+(num w : ℝ)/2^n))
    (fun y _ => 0.599+K*v y) (fun _ e => if e then 0 else 0.15910)
    (fun _ e => if e then 1.10669 else 0.84090)
    ?_ ?_ ?_ ?_ x t hx
  · intro y e _ _
    cases e <;> norm_num
  · intro y hy
    simp only [num,Nat.cast_zero,zero_div,add_zero,fourth,Real.sqrt_one]
    linarith only [mul_le_mul_of_nonneg_left (lo y hy) hk,hK]
  · intro y n e _ _ w hw _
    exact next n e w hw
  intro y n hy
  have he := mul_le_mul_of_nonneg_left (row y hy) hk
  have hc := mul_le_mul_of_nonneg_right hρ (zero_le_one.trans (lo y hy))
  simp only [move,Bool.false_eq_true,↓reduceIte,zero_add] at he ⊢
  linarith only [he,hc,lo y hy,h.total y,h.nn y false,h.nn y true]

theorem mean_quart_le (h : Fair q) (lo : ∀ x, x%3 ≠ 0 → 1 ≤ v x)
    (row : Row q v) (x t : ℕ) (hx : x%3 ≠ 0) :
    mean q x t (fun w => fourth (1+(num w : ℝ)/2^t)) ≤ 0.599 + 1.6*v x :=
  mean_quart_scaled (K:=1.6) (ρ:=0.96) h lo row (by norm_num) (by norm_num) x t hx

theorem mean_lg_scaled (h : Fair q) (lo : ∀ x, x%3 ≠ 0 → 1 ≤ v x)
    (row : ScaledRow q v ρ) (hK : 0.401 ≤ K) (hρ : 0.06391 ≤ K*(1-ρ))
    (x t : ℕ) (hx : x%3 ≠ 0) :
    mean q x t (fun w => lg (1+(num w : ℝ)/2^t)) ≤ 4*lg (0.599 + K*v x) := by
  let f := fun w : List Bool => fourth (1+(num w : ℝ)/2^t)
  have hp (w : List Bool) : 0 < f w := by unfold f fourth; positivity
  have he (w : List Bool) : lg (1+(num w : ℝ)/2^t) = 4 * lg (f w) := by
    have h₁ : (f w)^4 = 1+(num w : ℝ)/2^t := fourth_pow (by positivity)
    simpa only [h₁,Nat.cast_ofNat] using lg_pow (f w) 4
  have hc : 0 < 0.599 + K*v x := by
    have hv : 0 < v x := zero_lt_one.trans_le (lo x hx)
    have hk : 0 < K := by linarith only [hK]
    positivity
  simp only [he,expected_mul]
  exact mul_le_mul_of_nonneg_left
    (mean_lg_cap h x t f (fun w _ => hp w) _ hc
      (mean_quart_scaled h lo row hK hρ x t hx)) (by norm_num)

theorem mean_lg_le (h : Fair q) (lo : ∀ x, x%3 ≠ 0 → 1 ≤ v x)
    (row : Row q v) (x t : ℕ) (hx : x%3 ≠ 0) :
    mean q x t (fun w => lg (1+(num w : ℝ)/2^t)) ≤ 4*lg (0.599 + 1.6*v x) :=
  mean_lg_scaled (K:=1.6) (ρ:=0.96) h lo row (by norm_num) (by norm_num) x t hx

private theorem mono {z y : ℝ} (hz : 0 < z) (hle : z ≤ y) : lg z ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hz hle) (Real.log_nonneg (by norm_num))

theorem mean_lg_uniform (h : Fair q) (lo : ∀ x, x%3 ≠ 0 → 1 ≤ v x)
    (row : Row q v) (C : ℝ) (hi : ∀ x, x%3 ≠ 0 → v x ≤ C)
    (x t : ℕ) (hx : x%3 ≠ 0) :
    mean q x t (fun w => lg (1+(num w : ℝ)/2^t)) ≤ 4*lg (0.599 + 1.6*C) := by
  apply (mean_lg_le h lo row x t hx).trans
  exact mul_le_mul_of_nonneg_left (mono (by linarith only [lo x hx])
    (by linarith only [hi x hx])) (by norm_num)

theorem mean_lg_four (h : Fair q) (lo : ∀ x, x%3 ≠ 0 → 1 ≤ v x)
    (row : Row q v) (x t : ℕ) (hx : x%3 ≠ 0) :
    mean q x t (fun w => lg (1+(num w : ℝ)/2^t)) ≤ 4*lg (4*v x) := by
  apply (mean_lg_le h lo row x t hx).trans
  exact mul_le_mul_of_nonneg_left (mono (by linarith only [lo x hx])
    (by linarith only [lo x hx])) (by norm_num)

theorem mean_lg_lt (h : Fair q) (lo : ∀ x, x%3 ≠ 0 → 1 ≤ v x)
    (row : Row q v) (x t : ℕ) (hx : x%3 ≠ 0) (hi : v x ≤ 39) :
    mean q x t (fun w => lg (1+(num w : ℝ)/2^t)) < 24 := by
  apply lt_of_le_of_lt (mean_lg_le h lo row x t hx)
  have hp : 0 < 0.599+1.6*v x := by linarith only [lo x hx]
  have hu : 0.599+1.6*v x < 2^6 := by linarith only [hi]
  have hg := div_lt_div_of_pos_right (Real.log_lt_log hp hu)
    (Real.log_pos (by norm_num : (1:ℝ) < 2))
  change lg (0.599+1.6*v x) < lg (2^6) at hg
  rw [lg_pow,lg_two] at hg
  norm_num at hg
  linarith only [hg]

theorem mean_turns_le (h : Fair q) (lo : ∀ x, x%3 ≠ 0 → 1 ≤ v x)
    (row : Row q v) (x t l : ℕ) (hx : x%3 ≠ 0) (ht : 2^t ≤ 2*3^l) :
    mean q x t (fun w => lg ((turns l t (x,w):ℝ)+1)) ≤ 1+4*lg (0.599+1.6*v x) := by
  have ha : (2:ℝ)^t/3^l ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast ht)
  calc
    _ ≤ mean q x t (fun w => 1+lg (1+(num w : ℝ)/2^t)) := by
      refine expected_mono h (fun w _ _ => ?_)
      have hm := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (num w : ℝ)/2^t)
      calc
        _ ≤ lg (2 * (1 + (num w : ℝ)/2^t)) :=
          mono (by positivity) (by linarith only [turn_cost x t l w,hm])
        _ = _ := by rw [lg_mul (by norm_num) (by positivity),lg_two]
    _ ≤ _ := by
      rw [expected_add,expected_const h]
      exact add_le_add_right (mean_lg_le h lo row x t hx) _

theorem mean_turns_lt (h : Fair q) (lo : ∀ x, x%3 ≠ 0 → 1 ≤ v x)
    (row : Row q v) (x t l : ℕ) (hx : x%3 ≠ 0) (ht : 2^t ≤ 2*3^l)
    (hi : v x ≤ 33) :
    mean q x t (fun w => lg ((turns l t (x,w):ℝ)+1)) < 24 := by
  apply lt_of_le_of_lt (mean_turns_le h lo row x t l hx ht)
  have hp : 0 < 0.599+1.6*v x := by linarith only [lo x hx]
  have he : (0.599+1.6*v x)^4 < 2^23 :=
    lt_of_le_of_lt (pow_le_pow_left₀ hp.le (show 0.599+1.6*v x ≤ 0.599+1.6*33 by
      linarith only [hi]) 4) (by norm_num)
  have hg := div_lt_div_of_pos_right (Real.log_lt_log (pow_pos hp 4) he)
    (Real.log_pos (by norm_num : (1:ℝ) < 2))
  change lg ((0.599+1.6*v x)^4) < lg (2^23) at hg
  rw [lg_pow,lg_pow,lg_two] at hg
  norm_num at hg
  linarith only [hg]

#print axioms mean_lg_scaled
#print axioms mean_lg_le
#print axioms mean_lg_lt
#print axioms mean_turns_lt

end CollatzLocal.TritCube.Path.Fan.Quart
end
end
