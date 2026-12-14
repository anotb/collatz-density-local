module

public import Level.Count.Delay.DelayedShortInterp

/-!
# Reading a dyadic interval against the exact marked entries

A lift mod 2^h determines the turns through time u+h.  The first
u updates are independent of the lift.  At the next update the
odd lift translates both interpolation endpoints by 2^u.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short
open CollatzPosDens ArcInteger Five Five.Marked Five.Residual
noncomputable section

variable {s u i l n t j : ℕ} {a : ℤ} {p : ℝ} {x : ResidueGroup s}

def Encloses (x : ResidueGroup s) (p : ℝ) (t : ℕ) (r : ℕ → State) : Prop :=
  ∀ j ≤ t, ‖entry s t j x - interp p (r j)‖ ≤ width (r j)

theorem enclose_zero (p : ℝ) : ‖(0 : ℂ) - interp p zero‖ ≤ width zero := by
  simp [interp, zero, blend, val, value, Column.asPoint, Baby.coord, width]

theorem enclose_initial (x : ResidueGroup s) (p : ℝ) :
    Encloses x p 0 (fun _ => initial) := by
  intro j hj
  have hd : (D : ℂ) ≠ 0 := r48_ne
  obtain rfl := Nat.eq_zero_of_le_zero hj
  simp [entry_initial, interp, initial, blend, val, value, Column.asPoint, Baby.coord, width, hd]

def Matches (x : ResidueGroup s) (i l : ℕ) (p : ℝ) (t : ℕ) : Prop :=
  ∀ k, turn x t k = circle (mixR p (rad i l t k) (rad (i + 1) l t k))

theorem Encloses.advance {r : ℕ → State} (h : Encloses x p t r)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : Matches x i l p t) :
    Encloses x p (t + 1) (Short.advance i l t r) := by
  intro j hj
  let X := if j ≤ t then entry s t j x else 0
  let Y := if j = 0 then 0 else entry s t (j - 1) x
  have he : entry s (t + 1) j x = X / 2 + turn x t (j - 1) * Y / 2 := by
    rw [← push_entry, push]
    unfold X Y
    split_ifs <;> simp [mul_comm]
  have hx : ‖X - interp p (if j ≤ t then r j else zero)‖ ≤
      width (if j ≤ t then r j else zero) := by
    unfold X
    split
    · exact h _ ‹_›
    · exact enclose_zero _
  have hy : ‖Y - interp p (if j = 0 then zero else r (j - 1))‖ ≤
      width (if j = 0 then zero else r (j - 1)) := by
    unfold Y
    split
    · exact enclose_zero _
    · exact h _ (by omega)
  rw [he, ht (j - 1)]
  exact step_bound hp hp' i l t j _ _ hx hy

theorem enclose {n : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ t < n, Matches x i l p t) :
    Encloses x p n (Short.prefix i l n) := by
  induction n with
  | zero => exact enclose_initial _ _
  | succ n ih =>
    rw [Short.prefix]
    exact (ih (fun t ht => hm t (by omega))).advance hp hp' (hm _ (by omega))

theorem match_lift {b h : ℕ} (hb : (2 : ℤ) ^ 17 ∣ a + b * 3 ^ s)
    (he : (2 : ℝ) ^ u * a / 3 ^ s = (i + p) / 2 ^ l) (hh : h ≤ 17) (ht : t < u + h) :
    Matches (-(2 ^ u * (a : ResidueGroup s))) (i + (b % 2 ^ h) * 2 ^ (l + u)) l p t := by
  intro k
  let θ := (2 : ℝ) ^ u * a / 3 ^ s
  let r := b % 2 ^ h
  let z := b / 2 ^ h
  have hz : (b : ℝ) = r + 2 ^ h * z := by
    exact_mod_cast (Nat.mod_add_div b (2 ^ h)).symm
  have hr : angle θ u b t k = angle (θ + r * 2 ^ u) (u + h) z t k := by
    rw [angle, angle, hz, pow_add (2 : ℝ) u h]
    ring
  rw [phase_eq hb (by omega), show (2 : ℝ) ^ u * a / 3 ^ s = θ from rfl,
    hr, Trace.early _ ht, show θ = (i + p) / 2 ^ l from he]
  congr 1
  change angle _ _ _ _ _ = mixR p (rad (i + r * 2 ^ (l + u)) l t k) (rad (i + r * 2 ^ (l + u) + 1) l t k)
  simp only [angle, mixR, rad, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_zero,
    Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp
  ring

theorem prefix_bound (ha : Odd a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : (2 : ℝ) ^ u * a / 3 ^ s = (i + p) / 2 ^ l) (ht : t ≤ u) (j : ℕ) (hj : j ≤ t) :
    ‖entry s t j (-(2 ^ u * (a : ResidueGroup s))) -
      blend p (val (Short.prefix i l t j).lo) (val (Short.prefix i l t j).hi)‖ ≤
      (Short.prefix i l t j).err / (D : ℝ) := by
  obtain ⟨b, _, _, hb⟩ := odd_lift s ha
  have hm (v : ℕ) (hv : v < t) :
      Matches (-(2 ^ u * (a : ResidueGroup s))) i l p v := by
    simpa [Nat.mod_one] using match_lift hb he (show 0 ≤ 17 by decide) (show v < u + 0 by omega)
  exact enclose hp hp' hm j hj

theorem last_bound (ha : Odd a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : (2 : ℝ) ^ u * a / 3 ^ s = (i + p) / 2 ^ l) :
    Encloses (-(2 ^ u * (a : ResidueGroup s))) p (u + 1) (last i l u) := by
  have hx : Encloses (-(2 ^ u * (a : ResidueGroup s))) p u (Short.prefix i l u) :=
    prefix_bound ha hp hp' he le_rfl
  obtain ⟨b, _, ho, hb⟩ := odd_lift s ha
  apply hx.advance hp hp'
  have ho' : b % 2 = 1 := Nat.odd_iff.mp ho
  simpa [ho'] using match_lift hb he (show 1 ≤ 17 by decide) (show u < u + 1 by omega)

end
end CollatzLocal.Narrow.Delayed.Short
end
