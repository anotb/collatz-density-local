module

public import Level.Count.Forecast.NativeVerifyAll
public import Level.Count.Forecast.NativeSeedCheck
public import Level.Count.Forecast.NativePaid

/-!
# A timed native entrance at the 600-trit cut

One family of prepared 1028-bit heads supplies the mass 8.2 before
the final upper offset test. The clock stops at the 2044th one.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens.Level.FixedTime

theorem native_entrance_credit :
    NativePrep (NativeSeed.family NativeSeed.chosen) ∧
      8.232023294 ≤ (3 * 2^65 * 3^41 : ℝ) *
        bmass (nativeInitial (NativeSeed.family NativeSeed.chosen)) := by
  obtain ⟨hp,hq⟩ := NativeSeed.witnessed_sum NativeGrid.verified NativeSeed.chosen_paid
  rw [NativeSeed.chosen_total] at hq
  exact ⟨hp, (show (8.232023294 : ℝ) ≤ (↑(8232023294 : ℕ) : ℝ) / 1000000000 by
    norm_num).trans hq⟩

theorem native_entrance :
    ∃ P : Finset BWord, NativePrep P ∧
      8.2 ≤ (3 * 2^65 * 3^41 : ℝ) * bmass (nativeInitial P) :=
  NativeSeed.witnessed NativeGrid.verified NativeSeed.chosen_paid NativeSeed.chosen_value

end CollatzLocal.Narrow
end
