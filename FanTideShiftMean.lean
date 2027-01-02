module
public import FanTideShiftMark
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pass a scale through the entire inverse word. There is no displacement approximation at a prefix. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Scale
open Quart
set_option maxHeartbeats 2400000

def pay (u : ℝ) (t : ℕ) (w : List Bool) : ℝ := lg (1+u*((num w:ℝ)/2^t))

private theorem down (u : ℝ) (hu : 0 ≤ u) :
    fourth (u/2) ≤ 0.84090 * fourth u := by
  have ht := root_nn u
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [mul_pow,fourth_pow hu,fourth_pow (show 0 ≤ u/2 by positivity)]
  linarith only [hu]

private theorem skip_exact (u : ℝ) (t : ℕ) (w : List Bool) :
    pay u (t+1) (false::w) = pay (u/2) t w := by
  have hs : (num (false::w) : ℝ)/2^(t+1) = ((num w:ℝ)/2^t)/2 := by
    simp [num,bit,pow_succ]
    field_simp
  rw [pay,pay,hs]
  congr 2
  ring

private theorem mark_exact (u : ℝ) (hu : 0 ≤ u) (t : ℕ) (w : List Bool) (hw : w ∈ words t) :
    pay u (t+1) (true::w) = lg (1+u/2) + pay (3*u/(2+u)) t w := by
  have hl := (mem_words t w).mp hw
  have hs : (num (true::w) : ℝ)/2^(t+1) = 1/2+3*((num w:ℝ)/2^t)/2 := by
    simp [num,bit,pow_succ,hl]
    field_simp
  rw [pay,pay,hs,← lg_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

variable {q : Kernel} {v : ℕ → ℝ} {b : ℕ → Bool}

def Rows (q : Kernel) (v : ℕ → ℝ) (b : ℕ → Bool) : Prop :=
  ∀ x, x%3≠0 →
    q x false * (0.84090*v (2*x)) +
      q x true * (0.590+slope (b (move x true))*v (move x true)) ≤ v x

theorem scaled (hq : Fair q)
    (hv : ∀ x, x%3≠0 → 0 ≤ v x ∧ v x ≤ limit (b x))
    (row : Rows q v b) (x t : ℕ) (hx : x%3≠0)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    mean q x t (pay u t) ≤ fourth u * v x := by
  induction t generalizing x u with
  | zero =>
    have hm := mul_nonneg (root_nn u) (hv _ hx).1
    simpa [mean,words,prob,mass,pay,num,lg] using hm
  | succ t ih =>
    rw [mean_step]
    have hs : mean q (move x false) t (fun w => pay u (t+1) (false::w)) ≤
        fourth u * (0.84090*v (2*x)) := by
      simp only [skip_exact]
      have hunit := next_unit hx (show legal x false from Or.inl rfl)
      apply (ih _ hunit (u/2) (by positivity) (by linarith)).trans
      rw [←mul_assoc,mul_comm (fourth u)]
      exact mul_le_mul_of_nonneg_right (down u hu) (hv _ hunit).1
    have hm : q x true * mean q (move x true) t (fun w => pay u (t+1) (true::w)) ≤
        q x true * (fourth u * (0.590+slope (b (move x true))*v (move x true))) := by
      rcases (hq.nn x true).eq_or_lt with hz|hp
      · rw [←hz,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ hp.le
      have hunit := next_unit hx (hq.action x true hp)
      have hn : 3*u/(2+u) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hi := ih _ hunit _ (by positivity) hn
      calc
        _ ≤ mean q (move x true) t
            (fun w => lg (1+u/2) + pay (3*u/(2+u)) t w) :=
          expected_mono hq (fun w hw _ => (mark_exact u hu _ w hw).le)
        _ ≤ lg (1+u/2) + fourth (3*u/(2+u))*v (move x true) := by
          rw [expected_add,expected_const hq]
          exact add_le_add_right hi _
        _ ≤ _ := mark _ _ _ hu hu' (hv _ hunit).1 (hv _ hunit).2
    apply (add_le_add (mul_le_mul_of_nonneg_left hs (hq.nn _ _)) hm).trans
    have h := mul_le_mul_of_nonneg_left (row x hx) (root_nn u)
    linarith only [h]

theorem at_one (hq : Fair q)
    (hv : ∀ x, x%3≠0 → 0 ≤ v x ∧ v x ≤ limit (b x))
    (row : Rows q v b) (x t : ℕ) (hx : x%3≠0) :
    mean q x t (fun w => lg (1+(num w:ℝ)/2^t)) ≤ v x := by
  have he : pay 1 t = fun w => lg (1+(num w:ℝ)/2^t) := by
    funext w
    simp only [pay,one_mul]
  simpa only [he,one_mul,fourth,Real.sqrt_one] using
    scaled hq hv row x t hx 1 zero_le_one le_rfl

#print axioms scaled
#print axioms at_one
end CollatzLocal.TritCube.Path.Fan.Tide.Scale
end
end
