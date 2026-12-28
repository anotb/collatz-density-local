module

public import FourthReset
public import Level.Five.GateNarrowForecastApply
public import Level.Five.GateNarrowSelectApply

/-!
# Evaluating the reset with one mark at the existing forecast date

The clock window at 249882688, applied to the stream at 249848476
ones, tests the shifted strip [-1956,238424]. The comparison from
generation 144 onward works for this shifted mark with the same
upper costs. Thus the only reset test left is a backward convolution
at 943393 ones.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active ClockGrid ForecastSetup

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192
attribute [local irreducible] upperFine restrictNative fine family central strip

variable {t N : ℕ} {A : Finset BWord} {α : BWord → ℝ}

/-- Apply every checked clock comparison to an arbitrary terminal mark. -/
theorem transport {M : ℕ → ℝ} {L : ℕ → (ℕ → ℝ) → ℝ} (h : ClockControl M L)
    {j K : ℕ} (hl : 144 ≤ j) (hu : j ≤ 253) (hk : d (j + 3) ≤ K)
    {F : ℕ → ℝ} (hf : ForecastTest F) :
    L 144 (waitAvg (K - 943393) F) ≤
      L j (waitAvg (K - d (j + 3)) F) + spent j * M 144 := by
  induction j, hl using Nat.le_induction with
  | base =>
    rw [end_dates.2.1, spent, ClockGrid.start, Nat.cast_zero, zero_div, zero_mul, add_zero]
  | succ j hj ih =>
    have ht := (grid (j := j) (by omega)).later
    have he : d (j + 1 + 3) = d (j + 4) := rfl
    rw [he] at hk ⊢
    have hp := ih (by omega) (ht.le.trans hk)
    rw [show K - d (j + 3) = d (j + 4) - d (j + 3) + (K - d (j + 4)) by omega,
      waitAvg_add hf] at hp
    have hs := h.step j hj (by omega) _ (hf.avg (K - d (j + 4)))
    unfold forecastClockCost at hs
    linarith only [hp, hs]

noncomputable def resetMark : ℕ → ℝ :=
  waitAvg (249848476 - 943393) (clockWindow 249882688)

/-- The price of the earlier convolution. This uses only the forecast
at 943393 ones and scalar parameters from the old ledger. -/
def Opening (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) : Prop :=
  let β := extendWeight A α
  let M := total A β t
  0.003 + spent 246 * (M 144 + extra M) ≤ clock A β t 144 resetMark

private theorem mark_lower (hp : ForecastInitiation) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (hh : HighFine A α t) (ho : Opening A α t) :
    0.003 ≤ clock A (extendWeight A α) t 246 (clockWindow 249882688) := by
  obtain ⟨ht, ha, hs⟩ := hh
  have hw := extendWeight_weighted hA hα
  have hm := inherited_decreasing (extendWeight_inherited hA α)
  have h := forecast_laws hp hA hw hm ht
  have he : ∀ u ∈ A, extendWeight A α u = α u :=
    fun u hu => extendWeight_eq hA α hu (List.prefix_refl _)
  have hscore := congrArg (fun F : ResidueGroup 2400 → ℝ =>
    nativeScore (restrictNative F) (upperFine t)) (fine_congr he)
  have h₀ := entrance hA hw hm ht ha (hs.trans_eq hscore.symm) entrance_debit
  have hd : d (246 + 3) = 249848476 := by decide +kernel
  have hc := transport (h.controls h₀) (by decide : 144 ≤ 246) (by decide)
    hd.le (clockWindow_test 249882688)
  rw [hd, Nat.sub_self, waitAvg_zero, credited_start, credited] at hc
  unfold Opening resetMark at ho
  linarith only [ho,hc]

theorem Opening.stripMass (ho : Opening A α t) (hp : ForecastInitiation) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (hh : HighFine A α t) :
    StripMass t (family A 246) := by
  have hm := extendWeight_inherited hA α
  have hw := extendWeight_weighted hA hα
  have hl := mark_lower hp hA hα hh ho
  have hq : curQ 246 = 38539885 := by decide +kernel
  have hpos : 0 < curQ 246 := by rw [hq]; decide
  rw [clock, booked_zero hm t (by decide), add_zero, mark_window hpos, hq] at hl
  change 0.003 ≤ Active.scale * _
  rw [mul_sum]
  refine hl.trans (sum_le_sum (s := family A 246) fun u hu => ?_)
  rw [strip]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right Active.scale_pos.le (hw 246 (by decide) u hu).2)
    (sum_nonneg fun _ _ => rawTerm_nonneg _ _)

theorem Opening.visit (ho : Opening A α t) (hp : ForecastInitiation) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (hh : HighFine A α t)
    (hN : 2 ^ (150000000 : ℕ) * t ≤ N) : Visit 1959 120 N t :=
  (ho.stripMass hp hA hα hh).visit hh.1 (forecast_late hp hA hα hh.1 hh.2.1 hh.2.2) hN

#print axioms transport
#print axioms Opening.stripMass
#print axioms Opening.visit

end CollatzLocal.Narrow.Fourth
end

