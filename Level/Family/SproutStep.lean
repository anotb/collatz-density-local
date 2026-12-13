module

public import Level.Five.BlockTrace
public import Level.Five.ClockCount
import CollatzPosDens.Maps.SyracuseOfInverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Increasing inverse steps and both clocks

Each inverse letter uses at least three halvings. A path of r such
letters with E halvings grows from 1 to at least 2^(E-2r). This gives
both time bounds directly, including the clocks on the last two letters.
-/

@[expose] public section
namespace CollatzLocal.Sprout

open CollatzLocal.Five CollatzPosDens Finset FourRoute

/-- A single inverse letter with enough growth to keep the clocks bounded. -/
structure Step (x e y : ℕ) : Prop where
  large : 3 ≤ e
  eqn : 3 * y + 1 = 2 ^ e * x

/-- The ordinary and accelerated paths share a trace from 1. -/
def Fast (x : ℕ) : Prop := Odd x ∧ ∃ r E : ℕ, Trace 1 x r E ∧ 3 * r ≤ E

variable {N x y z e f : ℕ}

theorem Step.of_mod (he : 3 ≤ e) (h : 2 ^ e * x % 3 = 1) :
    Step x e (2 ^ e * x / 3) :=
  ⟨he, by omega⟩

theorem Step.odd (s : Step x e y) : Odd y := by
  have he := s.large
  have h : Even (2 ^ e * x) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
  rw [← s.eqn] at h
  obtain ⟨a, ha⟩ := h
  rw [Nat.odd_iff]
  omega

theorem Step.parent (s : Step x e y) (hx : Odd x) : collatzAccel y = x :=
  collatzAccel_eq_of_three_mul_add_one_eq s.eqn hx

theorem Step.grows (s : Step x e y) (hx : 0 < x) : x < y := by
  have h : 8 * x ≤ 2 ^ e * x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) s.large)
  rw [← s.eqn] at h
  omega

theorem Step.ordered (s : Step x e y) (t : Step x f z) (hx : 0 < x) (hef : e < f) :
    y < z := by
  have h := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) hef) hx
  rw [← s.eqn, ← t.eqn] at h
  omega

theorem Step.upper (s : Step x e y) (he : e ≤ f) : 3 * y ≤ 2 ^ f * x :=
  (Nat.le_succ _).trans (s.eqn.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide) he)))

/-- Adding six to the exponent preserves the outgoing residue modulo three. -/
theorem Step.shift (s : Step x e y) : Step x (e + 6) (64 * y + 21) := by
  refine ⟨by omega, ?_⟩
  rw [pow_add, mul_right_comm, ← s.eqn]
  ring

theorem fast_one : Fast 1 := ⟨odd_one, 0, 0, Trace.refl (by decide), le_rfl⟩

theorem Fast.advance (h : Fast x) (s : Step x e y) : Fast y := by
  obtain ⟨_, r, E, ht, hd⟩ := h
  have he := s.large
  exact ⟨s.odd, r + 1, E + e, ht.letter (by omega) s.odd s.eqn, by omega⟩

theorem Fast.mem_band (h : Fast x) (lo : N < 3 * x) (hi : x < N) :
    x ∈ clockBand N := by
  obtain ⟨hx, r, E, ht, hE⟩ := h
  have her : 2 * r ≤ E := by omega
  have hg : 2 ^ (E - 2 * r) ≤ x := by simpa only [mul_one] using ht.lower her
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (E - 2 * r))
    (by exact_mod_cast hg : (2 : ℝ) ^ (E - 2 * r) ≤ x)
  rw [Real.log_pow] at hlog
  have hhalf : (0.5 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have htime : ((E - 2 * r : ℕ) : ℝ) ≤ 2 * Real.log x := by
    linarith only [hlog, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (E - 2 * r))]
  have hbound : 3 * (r : ℝ) ≤ E := by exact_mod_cast hE
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  rw [Nat.cast_sub her, Nat.cast_mul, Nat.cast_ofNat] at htime
  refine mem_filter.mpr ⟨mem_range.mpr hi, lo, hx, ⟨r + E, Nat.le_floor ?_, ht.ordinary⟩,
    ⟨r, Nat.le_floor ?_, ht.accel odd_one hx⟩⟩
  · rw [Nat.cast_add]
    linarith only [htime, hbound, hr]
  · linarith only [htime, hbound, hr]

end CollatzLocal.Sprout
end
