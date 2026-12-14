module

public import Level.Count.Main.Count
public import Level.Count.Tree.TreePath

/-!
# Receiver heights and the reserved time

An inverse trace from 5 gives the return times of a receiver and of its
odd part. The same trace rules out two visits to that receiver.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Five FourRoute CollatzPosDens.Level.FixedTime

theorem trace_cost {u t r E : ℕ} (hu : 0 < u) (h : Trace u t r E) :
    ((r + E : ℕ) : ℝ) ≤ Real.logb 2 t + 3 * (r : ℝ) := by
  have hle : 2 ^ E ≤ 2 ^ (2*r) * t := by
    have h₁ : 2 ^ E * 1 ≤ 4 ^ r * t := (Nat.mul_le_mul_left _ hu).trans h.bounds.1
    rw [mul_one] at h₁
    rw [pow_mul]
    exact h₁
  have hp : (0 : ℝ) < t := by exact_mod_cast h.pos
  have ha := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 2 ^ E)
    (show (2 : ℝ) ^ E ≤ 2 ^ (2*r) * (t : ℝ) by exact_mod_cast hle)
  rw [Real.logb_mul (by positivity) hp.ne', Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at ha
  push_cast at *
  linarith only [ha]

theorem from_five_timed {t r E : ℕ} (p : Trace 5 t r E)
    (ht : 2 ^ 410064 ≤ t) (hr : r ≤ 636605) : Timed t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast p.pos
  have hτ : 410064 ≤ Real.logb 2 t := by
    have ha := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by positivity : (0:ℝ) < 2 ^ (410064 : ℕ))
      (show (2 : ℝ) ^ (410064 : ℕ) ≤ t by exact_mod_cast ht)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at ha
    push_cast at ha
    exact (mul_one _).symm.le.trans ha
  have htall : 1024 ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 10 ≤ 410064)).trans ht
  have start : Trace 1 5 1 4 :=
    (Trace.refl (by decide : 0 < 1)).letter (d := 4) (by decide) (by decide) (by decide)
  have hs : ¬ TPeriodic t := by
    rintro ⟨a,ha,hp⟩
    have hf : tmap^[E] t = 5 := trace_leads p
    have hn : ¬ TPeriodic 5 := not_tPeriodic_of_collatzAccel (r := 1)
      (by decide) (by decide) (start.accel (by decide) (by decide))
    apply hn
    refine ⟨a,ha,?_⟩
    conv_lhs => rw [← hf]
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp, hf]
  have ht1 := start.trans p
  refine ⟨htall,hs,1+r,1+r+(4+E),?_,ht1.ordinary,trace_cost (by decide) ht1,?_⟩
  · rw [ht1.oddPart_accel,oddPart_of_odd (by decide : Odd 1)]
  · have hcap : (r : ℝ) ≤ 636605 := by exact_mod_cast hr
    push_cast
    linarith only [hτ,hcap]

private theorem trace_lower {x t r E l : ℕ} (hx : 0 < x)
    (hw : Trace x t r E) (he : 2*r+l = E) : 2 ^ l ≤ t := by
  have h : 2 ^ E ≤ 4 ^ r * t :=
    (Nat.le_mul_of_pos_right _ hx).trans hw.bounds.1
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4 ^ r)
  calc
    _ = 2 ^ E := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add, he]
    _ ≤ _ := h

theorem receiver_low {x t : ℕ} (hx : 0 < x)
    (hw : Trace x t 8915 427894) : 2 ^ 410064 ≤ t :=
  trace_lower hx hw (by decide)

theorem receiver_high {x t : ℕ} (hx : x < 3 ^ 11315)
    (h : 3 ^ 8915 * t ≤ 2 ^ 427894 * x) : t ≤ 2 ^ 431698 := by
  have h3 : 3 ^ 2400 ≤ 2 ^ 3804 := by
    have hh := Nat.pow_le_pow_left (by decide +kernel : 3 ^ 200 ≤ 2 ^ 317) 12
    rw [← pow_mul,← pow_mul] at hh
    exact hh
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3 ^ 8915)
  calc
    _ ≤ 2 ^ 427894 * x := h
    _ ≤ 2 ^ 427894 * 3 ^ 11315 := Nat.mul_le_mul_left _ hx.le
    _ = 3 ^ 8915 * (2 ^ 427894 * 3 ^ 2400) := by
      rw [mul_left_comm, ← pow_add]
    _ ≤ 3 ^ 8915 * (2 ^ 427894 * 2 ^ 3804) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = _ := by rw [← pow_add]

end CollatzLocal.Narrow
end
