module

public import Level.Descent.Crossings.Shift

/-! Lifting the masked crossing up to any larger ternary scale. -/

@[expose] public section
namespace CollatzLocal.Line
open CollatzLocal.Descent hiding weight
open Finset CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

variable {a t k n m P Y : ℕ} {E : Finset ℕ}

theorem rise (ha : 0 < a) (hm : 92000 ≤ m) (hu : Y ≤ 9 * a)
    (hd : 3 ^ m ∣ a) (ht : 3 * (3 ^ t * a) ≤ P) (hk : 2 ^ 40 ≤ k) (hM : k ^ 2 ≤ m)
    (he : E.card * m ^ 8 ≤ Y) :
    observe 1 k (m + t) (6 * P) (mask Y E (cross (3 ^ t * a))) + 5000000 / ((m + t : ℕ) : ℝ) ≤
      observe 1 k m (6 * P) (mask Y E (cross a)) + 5000000 / (m : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ha' : 0 < 3 ^ t * a := by positivity
    have hd' : 3 ^ (m + t) ∣ 3 ^ t * a := by
      rw [Nat.add_comm, pow_add]
      exact Nat.mul_dvd_mul_left _ hd
    rw [pow_succ', mul_assoc] at ht
    have hp : 3 * (3 ^ t * a) ≤ P := by omega
    have hi : Y ≤ 3 * (3 ^ t * a) ∨ Y ≤ 9 * (3 ^ t * a) ∧ E.card * (m + t) ^ 8 ≤ Y := by
      rcases t.eq_zero_or_pos with rfl|h
      · exact .inr (by simpa using And.intro hu he)
      have hh := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0 < (3: ℕ)) h)
      rw [pow_one] at hh
      exact .inl (by omega)
    have hs := flux_step ha' hp (show 92000 ≤ m + t by omega) hd' hk
      (hM.trans (Nat.le_add_right _ _)) hi
    have hb : 2500000 / ((m + t : ℕ) : ℝ) ^ 2 + 5000000 / ((m + t + 1 : ℕ) : ℝ)
        ≤ 5000000 / ((m + t : ℕ) : ℝ) := by
      have h1 : 1 ≤ ((m + t : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + t by omega)
      rw [Nat.cast_add (m + t) 1, Nat.cast_one]
      field_simp
      linarith
    specialize ih hp
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    linarith only [ih, hs, hb]

theorem raised (ha : 0 < a) (hl : 3 * a ≤ Y) (hu : Y ≤ 9 * a)
    (hd : 3 ^ m ∣ a) (ht : 3 * (3 ^ t * a) ≤ P) (hk : 2 ^ 40 ≤ k) (hM : k ^ 2 ≤ m)
    (he : E.card * m ^ 8 ≤ Y) :
    observe 1 k m (6 * P) (mask Y E (cross (3 ^ t * a))) ≤ 15000000 / (m : ℝ) := by
  have hm : 92000 ≤ m := by have := (Nat.pow_le_pow_left hk 2).trans hM; omega
  have ha' : 0 < 3 ^ t * a := by positivity
  have hd' : 3 ^ (m + t) ∣ 3 ^ t * a := by
    rw [Nat.add_comm, pow_add]
    exact Nat.mul_dvd_mul_left _ hd
  have hb := (base_flux hl E k m (6 * P)).trans (boundary_bound ha hl hu (by omega) hd he k)
  have hi := rise ha hm hu hd ht hk hM he
  have htr := observe_prec ha' hd' (Nat.le_add_right m t)
    (mask_test Y E (test_cross _)) 1 k (6 * P)
  have hlow := (abs_le.mp htr).1
  have hc := full_band hm (Nat.le_add_right m t)
  have hsm : 1500000 / (m : ℝ) ^ 2 ≤ 750000 / (m : ℝ) := by
    have hp : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    field_simp
    linarith only [hp]
  have hn : (0 : ℝ) ≤ 5000000 / ((m + t : ℕ) : ℝ) := by positivity
  have hp : (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 := by positivity
  simp only [div_eq_mul_inv] at hi hn hsm hb hc hp ⊢
  linarith only [hi, hn, hb, hlow, hc, hsm, hp]

end CollatzLocal.Line
end
