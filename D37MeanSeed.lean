module
public import D37MeanDue
public import D37MeanPlaced
public import D37MeanStationary
public import D37MeanAllDates
public import D37SpanPassed

/-! Starting means and the single remaining clocked variance estimate. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport

theorem opening_means : ∀ j : ℕ, j = 20 ∨ j = 21 → (datum j).initial :=
  initials stationary ⟨vertices,placed⟩ all_dates

theorem opening_rows (h : Fluctuation.Tail.OpenBands) : TrioRows :=
  fun j hj => ⟨opening_means j hj, Fluctuation.Tail.both_noise h j hj⟩

#print axioms opening_means
#print axioms opening_rows
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
