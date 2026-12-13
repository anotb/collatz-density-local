module

public import Level.Header.Layout
public import Level.Growth.Split

/-!
# The two prices for binary positions

A position in the last 210 costs seven units, or one whole row.
All earlier positions cost one unit. The extra squared cost is
210 · (49 − 1) = 10080, regardless of the binary width.
-/

@[expose] public section
namespace FourRoute.Wide

open Finset
open Route.Moment (Marks)

def rows (j : ℕ) := (j + 6) / 7

def Used (m D : ℕ) (z y b : ℤ) (j : ℕ) (w : ℤ) : Prop :=
  ∃ x, Move m D z y b (rows j) x ∧ w = -Q * x

variable {m D : ℕ} {z y b : ℤ}

private theorem high {i k j : ℕ} {a : ℤ}
    (h : Small m D z y b)
    (hh : ∀ p < m, ∃ t c : ℤ, Small m D z y t ∧ Odd c ∧
        cost D z y t - cost D z y b = 2 ^ p * c)
    (he : i + k = m) (ha : Used m D z y b j a) :
    Choices k (k * 7) (k * 49) (fun s v => Used m D z y b (j+s) (a + 2 ^ i * v)) := by
  induction k generalizing i j a with
  | zero =>
    rw [zero_mul, zero_mul]
    exact .done (by simpa using ha)
  | succ k ih =>
    obtain ⟨t, c, ht, hc, hx⟩ := hh i (by omega)
    rw [Nat.succ_mul, Nat.succ_mul]
    refine Choices.bit (p := 7) hc ?_ ?_
    · refine (ih (by omega : i + 1 + k = m) ha).mono ?_
      intro s v hv
      rwa [pow_succ, mul_assoc] at hv
    · have hb : Used m D z y b (j+7) (a + 2 ^ i * c) := by
        obtain ⟨x, hmove, rfl⟩ := ha
        rw [Used, show rows (j+7) = rows j + 1 by unfold rows; omega]
        refine ⟨x + (t-b), hmove.add (single h ht), ?_⟩
        unfold cost at hx
        rw [← hx]
        ring
      refine (ih (by omega : i + 1 + k = m) hb).mono ?_
      intro s v hv
      rw [show j + (s+7) = j+7+s by omega,
        show a + 2 ^ i * (c + 2*v) = a + 2 ^ i * c + 2 ^ (i+1) * v by rw [pow_succ]; ring]
      exact hv

private theorem run_low {w j : ℕ} {v : ℤ} (H : Book)
    (hD : m ≤ D) (hm : w + 210 = m) (hz : ¬ (3 : ℤ) ∣ z)
    (hb : Small m D z y b) (hc : (2 : ℤ) ^ m ∣ cost D z y b)
    (hw : Marks coeff w j v) :
    ∃ a, a ≡ v [ZMOD (2 : ℤ) ^ w] ∧ Used m D z y b j a := by
  obtain ⟨f, hf, hs⟩ := layout H hz y hD hm (by unfold rows; omega : j ≤ 7 * rows j) hw
  let x := ∑ i ∈ range (rows j), (f i - b)
  refine ⟨-Q * x, ?_, x, ⟨?_, ?_⟩, rfl⟩
  · have hz' : cost D z y b ≡ 0 [ZMOD (2 : ℤ) ^ w] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ (by omega : w ≤ m)) hc)
    have hid : -Q * x = (∑ i ∈ range (rows j), cost D z y (f i)) -
        ∑ _i ∈ range (rows j), cost D z y b := by
      rw [← sum_sub_distrib]
      unfold x
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by unfold cost; ring
    have he : (∑ _i ∈ range (rows j), cost D z y b) ≡ 0 [ZMOD (2 : ℤ) ^ w] := by
      rw [sum_const, nsmul_eq_mul, Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (Int.modEq_zero_iff_dvd.mp hz') _
    rw [hid]
    simpa only [sub_zero] using hs.sub he
  · refine ⟨f, fun i hi => (hf i hi).1, ?_⟩
    unfold x
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_add_cancel]
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum fun i hi => (hf i (mem_range.mp hi)).diff hb).trans_eq
      (by rw [sum_const, card_range, nsmul_eq_mul])

theorem combined (H : Book) (hD : m + 40 ≤ D) (hm : 210 ≤ m)
    (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) :
    ∃ b, Small m D z y b ∧ Choices m (m + 1260) (m + 10080) (Used m D z y b) := by
  obtain ⟨b, hb, hc, hh⟩ := high_choices H hD hz y
  let w := m-210
  have he : w + 210 = m := by unfold w; omega
  have hex : Choices (w+210) (w+210*7) (w+210*49) (Used m D z y b) := by
    apply Choices.prepend (c := coeff) (fun i => Odd.pow (by decide : Odd (3 : ℤ)))
    intro j _ v hv
    obtain ⟨a, ha, hx⟩ := run_low H (by omega : m ≤ D) he hz hb hc hv
    exact ⟨a, ha, high hb hh he hx⟩
  rw [he, show w+210*7 = m+1260 by omega, show w+210*49 = m+10080 by omega] at hex
  exact ⟨b, hb, hex⟩

end FourRoute.Wide
end
