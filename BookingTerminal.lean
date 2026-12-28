module

public import BookingOmitted

/-!
# The single remaining clock estimate

For every stopped continuation compare the previously booked mass
plus the partial forecast with the shifted terminal window. This
requires no choice of crossing words or continuation approximation.
The larger K4 gap permits starting the estimate at generation 129.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Book

open Finset CollatzPosDens.Level.FixedTime Five Active

set_option exponentiation.threshold 2500
attribute [local irreducible] family stopped pending clipped booked

variable {A : Finset BWord} {α : BWord → ℝ} {N t j b : ℕ}

def Forecast (A : Finset BWord) (α : BWord → ℝ) (t b : ℕ) : Prop :=
  ∀ β : BWord → ℝ, Weighted A β → Decreasing A β → (∀ u ∈ A, β u = α u) →
    ∀ j K : ℕ, b ≤ j → j < 253 → d (j+3) ≤ K → K ≤ d (j+4) →
      0.00465 ≤ booked A β t j + pending A β t j K

theorem Date.bookings (a : Date N t j) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t)
    (hm : 0.00465 ≤ booked A (stopped A α N t) t j +
      pending A (stopped A α N t) t j (horizon N t)) : Bookings 80000000 N t := by
  have he := a.early hA hα ht (le_refl j)
  have hx := he.join (a.last hA hα ht)
    (d_le (Nat.zero_le j) (by have := a.index; omega)) a.lt.le
  have ho := omitted hA (stopped_weighted hA hα N t) ht a.index a.lt.le a.precision
  exact hx.finish (by linarith only [hm,ho]) (by linarith only [(grid_data a.index).2])

theorem from_date (a : Date N t j) (hb : b ≤ j) (ht : 1 ≤ t)
    (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (h : Forecast A α t b) : Bookings 80000000 N t :=
  a.bookings hA hα ht (h _ (stopped_weighted hA hα N t) (stopped_decreasing hA hα N t)
    (stopped_seed hA a.level α) j (horizon N t) hb a.index a.low a.high)

theorem forecast_bookings (ht : 1 ≤ t) (hn : 2 ^ (196641 : ℕ) * t ≤ N)
    (hu : N < 2 ^ (150000000 : ℕ) * t) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (h : Forecast A α t 129) :
    Bookings 80000000 N t := by
  have h₁ := level_low ht hn
  have h₂ := level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hu.le
  push_cast at h₁ h₂
  obtain ⟨j,hj,a⟩ := date_exists (N := N) (t := t)
    (by linarith only [h₁]) (by linarith only [h₂]) (by decide : 129 ≤ 252)
    (by rw [show d (129+3) = 465529 by decide +kernel]; push_cast; linarith only [h₁])
  exact from_date a hj ht hA hα h

theorem all_bookings (ht : 1 ≤ t) (hn : 2 ^ 1200 * t ≤ N)
    (hu : N < 2 ^ (150000000 : ℕ) * t) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (h : Forecast A α t 24) :
    Bookings 80000000 N t := by
  have h₁ := level_low ht hn
  have h₂ := level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hu.le
  push_cast at h₁ h₂
  obtain ⟨j,hj,a⟩ := date_exists (N := N) (t := t)
    (by linarith only [h₁]) (by linarith only [h₂]) (by decide : 24 ≤ 252)
    (by rw [show d (24+3) = 7399 by decide +kernel]; push_cast; linarith only [h₁])
  exact from_date a hj ht hA hα h

theorem terminal_of_forecast
    (h : ∀ (A : Finset BWord) (α : BWord → ℝ) (t : ℕ), Seed A →
      (∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) → HighFine A α t → Forecast A α t 24) :
    Terminal 1959 120 :=
  terminal_of_bookings fun A α t hA hα hs _ hn hu =>
    all_bookings hs.1 hn hu hA hα (h A α t hA hα hs)

#print axioms Date.bookings
#print axioms forecast_bookings
#print axioms all_bookings
#print axioms terminal_of_forecast

end CollatzLocal.Narrow.Fourth.Book
end
