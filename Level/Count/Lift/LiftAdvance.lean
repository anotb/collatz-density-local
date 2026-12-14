module

public import Level.Count.Lift.LiftPad

/-!
# Increasing the odd cost without losing deficit

Each of the six unit classes modulo nine can be routed to digit one
in exactly six shortcut steps using one odd inversion. Above these
two fixed low digits the affine coefficient is 64, hence invertible.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime

variable {G : Finset ℕ} {q R C i x y k : ℕ}

theorem Routed.doubles (h : Routed G q R C (2 ^ k * x)) : Routed G q R (C + k) x := by
  induction k generalizing x with
  | zero => simpa only [pow_zero, one_mul, add_zero] using h
  | succ k ih =>
    rw [pow_succ, mul_assoc] at h
    exact (ih h).double

theorem Routed.letter (h : Routed G q R C y) (he : 3 * y + 1 = 2 * x) :
    Routed G q (R + 1) (C + 1) x := by
  obtain ⟨w, hw, hr, a, ha, hb, hc⟩ := h
  refine ⟨true :: w, by simp [hw], by simp [ones] at hr ⊢; exact hr,
    a, ha, hb, ?_⟩
  rw [Fold.numerator, hw, ← add_assoc q R 1, pow_succ' (3 : ℕ) (q + R),
    pow_succ' (3 : ℕ) R, pow_succ (2 : ℕ) C, mul_assoc (2 ^ C), ← he]
  calc
    _ = 2 ^ C + 3 * (Fold.numerator w + 3 ^ R * a) := by ring
    _ ≡ 2 ^ C + 3 * (2 ^ C * y) [MOD 3 * 3 ^ (q + R)] := (hc.mul_left' 3).add_left _
    _ = _ := by ring

private theorem six_branch (hi : i = 1 ∨ i = 2) (t : ℕ) (ht : t < 3) :
    ∃ e s u b : ℕ, e + s = 5 ∧ 3 * u + 1 = 2 ^ (e + 1) * (i + 3 * t) ∧
      2 ^ s * u = 1 + 3 * b := by
  rcases hi with rfl | rfl <;> interval_cases t
  · exact ⟨1, 4, 1, 5, by decide⟩
  · exact ⟨5, 0, 85, 28, by decide⟩
  · exact ⟨3, 2, 37, 49, by decide⟩
  · exact ⟨2, 3, 5, 13, by decide⟩
  · exact ⟨4, 1, 53, 35, by decide⟩
  · exact ⟨0, 5, 5, 53, by decide⟩

private theorem six_route {e s u b t Y : ℕ} (he : e + s = 5)
    (hu : 3 * u + 1 = 2 ^ (e + 1) * (i + 3 * t)) (hb : 2 ^ s * u = 1 + 3 * b)
    (h : Routed G q R C (1 + 3 * (b + 2 ^ 6 * Y))) :
    Routed G q (R + 1) (C + 6) (i + 3 * (t + 3 * Y)) := by
  let v := u + 3 * 2 ^ (e + 1) * Y
  have h₁ : 3 * v + 1 = 2 * (2 ^ e * (i + 3 * (t + 3 * Y))) := by
    calc
      _ = 3 * u + 1 + 2 ^ (e + 1) * (9 * Y) := by unfold v; ring
      _ = _ := by rw [hu, pow_succ]; ring
  have h₂ : 2 ^ s * v = 1 + 3 * (b + 2 ^ 6 * Y) := by
    have hpow : 2 ^ s * 2 ^ (e + 1) = 2 ^ 6 := by
      rw [← pow_add, show s + (e + 1) = 6 by omega]
    unfold v
    rw [mul_add, hb, ← hpow]
    ring
  rw [← h₂] at h
  rw [show C + 6 = C + s + 1 + e by omega]
  exact (h.doubles.letter h₁).doubles

theorem bad_advance (G : Finset ℕ) (hq : 0 < q) (R C : ℕ) (hi : i = 1 ∨ i = 2) :
    bad G q (R + 1) (C + 6) i ≤ 3 * bad G q R C 1 := by
  classical
  choose! e s u b he hu hb using six_branch hi
  let n := q + R - 1
  let B := (range (3 ^ n)).filter fun Y => ¬ Routed G q R C (1 + 3 * Y)
  let f (t Y : ℕ) := (b t + 2 ^ 6 * Y) % 3 ^ n
  have hpow : 3 ^ (q + R) = 3 * 3 ^ n := by
    rw [← pow_succ', show n + 1 = q + R by unfold n; omega]
  have hsize (X : ℕ) (hX : X < 3 ^ (q + (R + 1) - 1)) : X / 3 ∈ range (3 ^ n) := by
    rw [show q + (R + 1) - 1 = q + R by omega, hpow, mul_comm] at hX
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr hX)
  have hcard : bad G q (R + 1) (C + 6) i ≤ (range 3 ×ˢ B).card := by
    apply card_le_card_of_injOn fun X => (X % 3, f (X % 3) (X / 3))
    · intro X hX
      have ht : X % 3 < 3 := Nat.mod_lt _ (by decide)
      refine mem_product.mpr ⟨mem_range.mpr ht, mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩⟩
      intro h
      have hm : 1 + 3 * f (X % 3) (X / 3) ≡
          1 + 3 * (b (X % 3) + 2 ^ 6 * (X / 3)) [MOD 3 ^ (q + R)] := by
        rw [hpow]
        exact ((Nat.mod_modEq _ _).mul_left' 3).add_left 1
      have hh := six_route (he _ ht) (hu _ ht) (hb _ ht) (h.congr hm)
      rw [Nat.mod_add_div] at hh
      exact (mem_filter.mp hX).2 hh
    · intro X hX Y hY h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      rw [h₁] at h₂
      have h₃ := high_injective 6 n (b (Y % 3))
        (hsize X (mem_range.mp (mem_filter.mp hX).1))
        (hsize Y (mem_range.mp (mem_filter.mp hY).1)) h₂
      exact (Nat.mod_add_div X 3).symm.trans (by rw [h₁, h₃]; exact Nat.mod_add_div Y _)
  rw [card_product, card_range] at hcard
  exact hcard

theorem Deficit.advance (h : Deficit G q R C x) (hq : 0 < q) :
    Deficit G q (R + 1) (C + 6) x := by
  intro i hi
  have hb := bad_advance G hq R C hi
  have hpow : 3 ^ (q + (R + 1) - 1) = 3 * 3 ^ (q + R - 1) := by
    rw [← pow_succ', show q + (R + 1) - 1 = q + R - 1 + 1 by omega]
  rw [hpow, mul_pow]
  refine le_trans (Nat.mul_le_mul_right (2 ^ x) (Nat.pow_le_pow_left hb 65536)) ?_
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (h 1 (.inl rfl))

theorem Deficit.inherit {R' C' : ℕ} (h : Deficit G q R C x) (hq : 0 < q)
    (hr : R ≤ R') (hc : C + 6 * (R' - R) ≤ C') (hy : y ≤ x) :
    Deficit G q R' C' y := by
  have hp (k : ℕ) : Deficit G q (R + k) (C + 6 * k) x := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Nat.mul_succ, ← add_assoc C]
      exact ih.advance hq
  have h₁ := hp (R' - R)
  rw [Nat.add_sub_of_le hr] at h₁
  exact h₁.mono hq hc hy

end CollatzLocal.Narrow
end
