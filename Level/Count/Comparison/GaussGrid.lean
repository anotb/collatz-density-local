module

public import Level.Count.Comparison.GaussGridExp
public import Level.Count.Comparison.Mills
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Gaussian grid invariant

A single state records both the exponential needed by the next strip
and the normal tail ratio. Starting at 56, the invariant is preserved
by each step of size 1/2048 and gives the bounds at every table index.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.Grid

def Valid (s : Grid) (i : ℕ) : Prop :=
  Encloses s.a s.b (Real.exp (-(coord i * (1 / 2048)))) ∧
  Encloses s.l s.u (mills (coord i))

theorem start_valid : start.Valid 126976 := by
  have e : coord 126976 = 56 := by norm_num [coord]
  unfold Valid
  rw [e]
  refine ⟨start_exp, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left mills_56.1 cast_scale_pos.le)
    norm_num [start, scale]
  · refine (mul_le_mul_of_nonneg_left mills_56.2 cast_scale_pos.le).trans ?_
    norm_num [start, scale, up]

variable {s : Grid} {i : ℕ}

theorem Valid.step (h : s.Valid (i + 1)) : (s.step i).Valid i := by
  have he := exp_next h.1
  have hr := h.2
  rw [coord_succ] at hr
  exact ⟨he, ratio_next he hr (strip_bounds he) (mills_step (coord i) (1 / 2048) (by norm_num))⟩

theorem Valid.four (h : s.Valid (4 * (i + 1))) : (s.four i).Valid (4 * i) := by
  rw [Nat.mul_add, Nat.mul_one] at h
  exact h.step.step.step.step

theorem Valid.bounds (h : s.Valid (4 * i)) :
    (s.l : ℝ) ≤ 2 ^ 128 * mills (((i : ℝ) - 3072) / 512) ∧
    2 ^ 128 * mills (((i : ℝ) - 3072) / 512) ≤ s.u := by
  have e : coord (4 * i) = ((i : ℝ) - 3072) / 512 := by
    unfold coord
    push_cast
    ring
  simpa only [Encloses, e, scale, Nat.cast_pow, Nat.cast_ofNat] using h.2

end CollatzLocal.Narrow.Gauss.Grid
end
