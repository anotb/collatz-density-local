module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-!
# A two-profile lower bound for a clocked real interval

Only two static functions need checking. Their weights depend on the
count and duration. Taking the positive part after subtraction lets the
second function suppress branches whose clocks have become too early.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open MeasureTheory

/-- The two tilted transfer inequalities are only needed on the common support. -/
structure NativeTables where
  F : ℝ → ℝ
  H : ℝ → ℝ
  z : ℝ
  s : ℝ
  d : ℝ
  e : ℝ
  hz : 0 ≤ z
  hs : 0 ≤ s
  hd : 0 ≤ d
  he : 0 ≤ e
  intF : ∀ a b, IntervalIntegrable F volume a b
  intH : ∀ a b, IntervalIntegrable H volume a b
  outside : ∀ x, (x < 0 ∨ 8192 ≤ x) → F x = 0 ∧ H x = 0
  lower : ∀ x, 0 ≤ x → x < 8192 →
    F x ≤ d * (F (2*x) + z / 3 * F ((2*x-1)/3))
  upper : ∀ x, 0 ≤ x → x < 8192 →
    e * (H (2*x) + s / 3 * H ((2*x-1)/3)) ≤ H x

namespace NativeTables

variable (T : NativeTables) (j t : ℕ)

noncomputable def signed (x : ℝ) : ℝ :=
  T.z ^ j * T.d ^ t * T.F x - T.s ^ j * T.e ^ t * T.H x

noncomputable def density (x : ℝ) : ℝ := max 0 (T.signed j t x)

theorem zero_outside (x : ℝ) (h : x < 0 ∨ 8192 ≤ x) : T.density j t x = 0 := by
  obtain ⟨hf,hh⟩ := T.outside x h
  simp only [density, signed, hf, hh, mul_zero, sub_self, max_self]

theorem nonneg (x : ℝ) : 0 ≤ T.density j t x := le_max_left _ _

theorem signed_le (x : ℝ) : T.signed j t x ≤ T.density j t x := le_max_right _ _

theorem density_step (x : ℝ) :
    T.density j t x ≤
      T.density j (t+1) (2*x) + T.density (j+1) (t+1) ((2*x-1)/3) / 3 := by
  have hp := add_nonneg (T.nonneg j (t+1) (2*x))
    (div_nonneg (T.nonneg (j+1) (t+1) ((2*x-1)/3)) (by norm_num : (0 : ℝ) ≤ 3))
  by_cases hx : x < 0 ∨ 8192 ≤ x
  · rw [T.zero_outside j t x hx]
    exact hp
  push Not at hx
  refine max_le hp ?_
  refine le_trans ?_ (add_le_add (T.signed_le j (t+1) (2*x))
    (div_le_div_of_nonneg_right (T.signed_le (j+1) (t+1) ((2*x-1)/3)) (by norm_num)))
  have hF := mul_le_mul_of_nonneg_left (T.lower x hx.1 hx.2)
    (mul_nonneg (pow_nonneg T.hz j) (pow_nonneg T.hd t))
  have hH := mul_le_mul_of_nonneg_left (T.upper x hx.1 hx.2)
    (mul_nonneg (pow_nonneg T.hs j) (pow_nonneg T.he t))
  simp only [signed, pow_succ]
  linear_combination hF + hH

theorem integrable (a b : ℝ) : IntervalIntegrable (T.density j t) volume a b := by
  have h : IntervalIntegrable (T.signed j t) volume a b :=
    ((T.intF a b).const_mul _).sub ((T.intH a b).const_mul _)
  have heq : T.density j t = fun x => (T.signed j t x + |T.signed j t x|) / 2 := by
    funext x
    unfold density
    rcases le_total 0 (T.signed j t x) with h0 | h0
    · rw [max_eq_right h0, abs_of_nonneg h0]; ring
    · rw [max_eq_left h0, abs_of_nonpos h0]; ring
  rw [heq]
  exact (h.add h.abs).div_const _

noncomputable def charge (a b : ℝ) : ℝ := ∫ x in a..b, T.density j t x

private theorem linear_integrable (a b c k : ℝ) (hc : c ≠ 0) :
    IntervalIntegrable (fun x => T.density j t (c*x-k)) volume a b := by
  have h := ((T.integrable j t (c*a-k) (c*b-k)).comp_sub_right k)
  rw [sub_add_cancel, sub_add_cancel] at h
  have hh := h.comp_mul_left (c := c)
  rw [mul_div_cancel_left₀ _ hc, mul_div_cancel_left₀ _ hc] at hh
  exact hh

theorem charge_step {a b : ℝ} (hab : a ≤ b) :
    T.charge j t a b ≤ (T.charge j (t+1) (2*a) (2*b) +
      T.charge (j+1) (t+1) ((2*a-1)/3) ((2*b-1)/3)) / 2 := by
  have h0 := T.linear_integrable j (t+1) a b 2 0 (by norm_num)
  simp only [sub_zero] at h0
  have h1 := (T.linear_integrable (j+1) (t+1) a b (2/3) (1/3) (by norm_num)).div_const 3
  have he (x : ℝ) : (2/3)*x - 1/3 = (2*x-1)/3 := by ring
  refine (intervalIntegral.integral_mono hab (T.integrable j t a b) (h0.add h1)
    (fun x => by dsimp only; rw [he]; exact T.density_step j t x)).trans ?_
  rw [intervalIntegral.integral_add h0 h1, intervalIntegral.integral_comp_mul_left _ (by norm_num),
    intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_sub _ (by norm_num), he, he]
  simp only [charge, smul_eq_mul]
  exact le_of_eq (by ring)

theorem charge_vanish {a b : ℝ} (hab : a ≤ b) (hout : b ≤ 0 ∨ 8192 ≤ a) :
    T.charge j t a b = 0 := by
  have he : Set.EqOn (T.density j t) (fun _ => 0) (Set.Ioo a b) := by
    intro x hx
    apply T.zero_outside j t x
    rcases hout with h | h
    · exact Or.inl (hx.2.trans_le h)
    · exact Or.inr (h.trans hx.1.le)
  rw [charge, intervalIntegral.integral_congr_Ioo_of_le hab he]
  simp

theorem charge_cap {a b : ℝ} (hab : a ≤ b) :
    T.charge j t a b ≤ T.charge j t 0 8192 := by
  let l := min a 0
  let r := max b 8192
  have hl : l ≤ 0 := min_le_right _ _
  have hr : 8192 ≤ r := le_max_right _ _
  have h0 := intervalIntegral.integral_add_adjacent_intervals (T.integrable j t l 0)
    (T.integrable j t 0 8192)
  have h1 := intervalIntegral.integral_add_adjacent_intervals (T.integrable j t l 8192)
    (T.integrable j t 8192 r)
  have he : T.charge j t l r = T.charge j t 0 8192 := by
    change T.charge j t l 0 + T.charge j t 0 8192 = T.charge j t l 8192 at h0
    change T.charge j t l 8192 + T.charge j t 8192 r = T.charge j t l r at h1
    rw [← h1, ← h0, T.charge_vanish j t hl (Or.inl le_rfl),
      T.charge_vanish j t hr (Or.inr le_rfl), zero_add, add_zero]
  rw [← he]
  exact intervalIntegral.integral_mono_interval (min_le_left _ _) hab (le_max_left _ _)
    (Filter.Eventually.of_forall (T.nonneg j t)) (T.integrable j t l r)

end NativeTables

end CollatzLocal.Narrow
end
