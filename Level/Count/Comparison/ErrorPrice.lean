module

public import Level.Count.Comparison.ErrorBase
public import Level.Count.Comparison.ErrorExcess
public import Level.Count.Comparison.ActiveDefs
public import Level.Count.Forecast.ForecastLedger

/-!
# The analytic obligations at the fine precision

Each generation has a scalar endpoint price expressed by finite
binomial sums. The remaining costs are one common second-moment
bound and one half-norm bound for all old parent times.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

def earlyEdge (j : ℕ) : ℕ := 2 * d j - lo j
def lateEdge (j : ℕ) : ℕ := 2 * d j + hi j

noncomputable def endpointFee (j i : ℕ) : ℝ :=
  shortfall (d i - d j) (lateEdge i - lateEdge j) +
  surplus (d i - d j) (earlyEdge i - earlyEdge j)

noncomputable def endpointCost (j : ℕ) : ℝ :=
  if look j = 1 + look (j+1) then 0 else 0.376 * endpointFee j (j + look j + 1)

theorem endpointCost_single {j : ℕ} (hj : 30 ≤ j) :
    endpointCost j = 0.376 * endpointFee j (j+1) := by
  simp [endpointCost, look_zero hj, look_zero (show 30 ≤ j + 1 by omega)]

def ErrorPrice (j : ℕ) : Prop :=
  ∃ E b : ℝ, (∀ S ∈ window j,
    BandBound (curQ j) (nextQ j) (law j (look j) (nextQ j) S) E (2 * b)) ∧
    √(0.376 * (window j).card * E) ≤ forecastE j ∧
    0.376 * (window j).card * b + endpointCost j ≤ forecastF j

theorem ErrorPrice.endpoint {j : ℕ} (hp : ErrorPrice j) : endpointCost j ≤ forecastF j := by
  obtain ⟨_, b, hc, _, hr⟩ := hp
  have hm : 2 * d j ∈ window j := mem_window.mpr ⟨by omega, by omega⟩
  obtain ⟨_, _, _, _, hb⟩ := hc _ hm
  have hb' : 0 ≤ 2 * b := by
    refine le_trans ?_ hb
    rw [residueAvg_def]
    positivity
  have hb₀ : 0 ≤ b := by linarith only [hb']
  exact (le_add_of_nonneg_left (by positivity)).trans hr

end CollatzLocal.Narrow
end
