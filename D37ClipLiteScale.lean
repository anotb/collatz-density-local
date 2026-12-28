module

public import D37ClipLiteInts
public import D37ClipLite
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip

open Finset Real

/-- Certified digit scales through width 3400. -/
def alpha (m : ℕ) : ℝ := (Coef.val m : ℝ) / Coef.den

private theorem den_pos : (0:ℝ) < Coef.den := by
  exact_mod_cast (by decide : 0 < Coef.den)

theorem alpha_zero : alpha 0 = 1 := by
  rw [alpha,Coef.start.1,div_self den_pos.ne']

theorem alpha_one : alpha 1 = 1 := by
  rw [alpha,Coef.start.2,div_self den_pos.ne']

theorem alpha_pos {m : ℕ} (hm : m ≤ 3400) : 0 < alpha m :=
  div_pos (Nat.cast_pos.mpr (Coef.table hm).1) den_pos

private theorem transfer {m n c : ℕ} (hc : 0 < c)
    (h : Coef.step c (Coef.val m) (Coef.val n)) :
    alpha n ^ 2 ≤ alpha m ^ 2 * (1 - alpha m ^ 2 / (c:ℝ)) := by
  have h' : (c:ℝ)*(Coef.den:ℝ)^2*(Coef.val n:ℝ)^2+(Coef.val m:ℝ)^4 ≤
      (c:ℝ)*(Coef.den:ℝ)^2*(Coef.val m:ℝ)^2 := by
    unfold Coef.step at h
    exact_mod_cast h
  have hd := den_pos
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  unfold alpha
  field_simp
  linarith only [h']

theorem alpha_step {m : ℕ} (hn : 1 ≤ m) (hm : m+1 ≤ 3400) :
    alpha (m+1)^2 ≤ alpha m ^ 2 * (1 - alpha m ^ 2 / 4) := by
  have h := ((Coef.table hm).2.2.resolve_left (by omega)).1
  rw [Nat.add_sub_cancel] at h
  simpa only [Nat.cast_ofNat] using transfer (by decide : 0 < 4) h

theorem alpha_pair {m : ℕ} (hm : m+2 ≤ 3400) :
    alpha (m+2)^2 ≤ alpha m ^ 2 * (1 - alpha m ^ 2 / 2) := by
  have h := ((Coef.table hm).2.2.resolve_left (by omega)).2
  rw [Nat.add_sub_cancel] at h
  simpa only [Nat.cast_ofNat] using transfer (by decide : 0 < 2) h

private theorem width_bound {m k : ℕ} (h : 4 * Coef.den^2 ≤ Coef.val m ^ 2 * k) :
    4 ≤ alpha m ^ 2 * k := by
  unfold alpha
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos den_pos _)]
  exact_mod_cast h

theorem alpha_width {m : ℕ} (hm : m ≤ 3400) : 4 ≤ alpha m ^ 2 * ((m:ℝ)+23) := by
  simpa only [Nat.cast_add,Nat.cast_ofNat] using width_bound (Coef.table hm).2.1

theorem alpha_upper : 4 ≤ alpha 64 ^ 2 * 77 := by
  simpa only [Nat.cast_ofNat] using width_bound Coef.short

#print axioms alpha_pos
#print axioms alpha_step
#print axioms alpha_pair
#print axioms alpha_width
#print axioms alpha_upper

end CollatzLocal.Narrow.DensityRoute.Port.Clip
end
end
