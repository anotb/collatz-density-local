module
public import TritCubeMixBase
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One common mixture for the two possible next signs, including empty
branches of a prefix tree. -/
@[expose] public section
namespace CollatzLocal.TritCube
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem cube_root (r : ℝ) (hr : 0 ≤ r) : ∃ z : ℝ, 0 ≤ z ∧ z^3 = r := by
  have h1 : 1 ≤ r+1 := by linarith only [hr]
  have h3 : r ≤ (r+1)^3 := by
    calc
      r ≤ (r+1)^1 := by rw [pow_one]; exact le_add_of_nonneg_right zero_le_one
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hcont : Continuous (fun x : ℝ => x^3) := continuous_pow 3
  have h : r ∈ Set.Icc ((0:ℝ)^3) ((r+1)^3) := ⟨by simpa using hr,h3⟩
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (zero_le_one.trans h1) hcont.continuousOn h
  exact ⟨z,hz.1,he⟩

private theorem normalized (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x^3 + y^3 ≤ 2 ∧
      x^3*(a+b) = 2*a ∧ y^3*(a+b) = 2*b := by
  by_cases h : a+b = 0
  · have ea : a = 0 := by linarith only [ha,hb,h]
    have eb : b = 0 := by linarith only [ha,hb,h]
    exact ⟨0,0,le_rfl,le_rfl,by norm_num,by rw [ea,eb]; norm_num,by rw [ea,eb]; norm_num⟩
  obtain ⟨x,hx,ex⟩ := cube_root (2*a/(a+b)) (by positivity)
  obtain ⟨y,hy,ey⟩ := cube_root (2*b/(a+b)) (by positivity)
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · rw [ex,ey,← add_div,← mul_add,mul_div_cancel_right₀ _ h]
  · rw [ex,div_mul_cancel₀ _ h]
  · rw [ey,div_mul_cancel₀ _ h]

private theorem gain_identity (m : Mix) (s : Bool) :
    (10:ℝ)^12 * gain m s = ∑ i, m.w i * (price (orient s i).val : ℝ) := by
  rw [gain,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fee, mul_left_comm, mul_div_cancel₀ _ (by norm_num : (10:ℝ)^12 ≠ 0)]

private theorem cubic {x g a d : ℝ} (h : x^2 ≤ g) (he : x^3*d = 2*a) :
    (2*a)^2 ≤ g^3*d^2 := by
  calc
    _ = (x^3*d)^2 := by rw [he]
    _ = (x^2)^3*d^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h _) (sq_nonneg _)

theorem exists_mix (n0 n1 : ℕ) :
    ∃ m : Mix, ∀ s : Bool, (2 * ((if s then n1 else n0 : ℕ) : ℝ))^2 ≤
      (gain m s)^3 * ((n0 : ℝ)+(n1 : ℝ))^2 := by
  obtain ⟨x,y,hx,hy,hc,ex,ey⟩ := normalized n0 n1 (by positivity) (by positivity)
  obtain ⟨w,hn,hs,hX,hY⟩ := hull_table x y hx hy hc
  let m : Mix := ⟨w,hn,hs⟩
  have h0 : x^2 ≤ gain m false := by
    refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 10^12)
    rw [gain_identity]
    exact hX
  have h1 : y^2 ≤ gain m true := by
    refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 10^12)
    rw [gain_identity]
    exact hY
  refine ⟨m,?_⟩
  intro s
  cases s with
  | false => exact cubic h0 ex
  | true => exact cubic h1 ey

noncomputable def mixture (n0 n1 : ℕ) : Mix :=
  Classical.choose (exists_mix n0 n1)

theorem mixture_le (n0 n1 : ℕ) (s : Bool) :
    (2 * ((if s then n1 else n0 : ℕ) : ℝ))^2 ≤
      (gain (mixture n0 n1) s)^3 * ((n0 : ℝ)+(n1 : ℝ))^2 :=
  Classical.choose_spec (exists_mix n0 n1) s

#print axioms cube_root
#print axioms exists_mix
#print axioms mixture_le
end CollatzLocal.TritCube
end
