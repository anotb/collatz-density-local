module

public import Level.Count.Forecast.SuffixSound
public import Level.Count.Forecast.SuffixVector
public import Level.Count.Delay.DelayedFare
import Mathlib.Tactic.IntervalCases
public import Level.Count.Forecast.SuffixRowsA
public import Level.Count.Forecast.SuffixRowsB
public import Level.Count.Forecast.SuffixRowsH
public import Level.Count.Forecast.SuffixRowsN
public import Level.Count.Forecast.SuffixRowsT
public import Level.Count.Forecast.SuffixRowsZ
public import Level.Count.Forecast.SuffixRowsAC

/-! The long-suffix estimates at all 29 lengths and 271 shifts. -/

@[expose] public section
namespace CollatzLocal.Narrow.Suffix

private theorem covered {M : ℕ} (hm : Supported M) : ∃ r, valid M r := by
  unfold Supported at hm
  obtain ⟨k,hk,rfl⟩ : ∃ k, k < 29 ∧ M = 28 + 18*k :=
    ⟨(M-28)/18, by omega, by omega⟩
  interval_cases k
  · exact ⟨unpack Calc.recordA, unpack_check (by decide) Calc.validA⟩
  · exact ⟨unpack Calc.recordB, unpack_check (by decide) Calc.validB⟩
  · exact ⟨unpack Calc.recordC, unpack_check (by decide) Calc.validC⟩
  · exact ⟨unpack Calc.recordD, unpack_check (by decide) Calc.validD⟩
  · exact ⟨unpack Calc.recordE, unpack_check (by decide) Calc.validE⟩
  · exact ⟨unpack Calc.recordF, unpack_check (by decide) Calc.validF⟩
  · exact ⟨unpack Calc.recordG, unpack_check (by decide) Calc.validG⟩
  · exact ⟨unpack Calc.recordH, unpack_check (by decide) Calc.validH⟩
  · exact ⟨unpack Calc.recordI, unpack_check (by decide) Calc.validI⟩
  · exact ⟨unpack Calc.recordJ, unpack_check (by decide) Calc.validJ⟩
  · exact ⟨unpack Calc.recordK, unpack_check (by decide) Calc.validK⟩
  · exact ⟨unpack Calc.recordL, unpack_check (by decide) Calc.validL⟩
  · exact ⟨unpack Calc.recordM, unpack_check (by decide) Calc.validM⟩
  · exact ⟨unpack Calc.recordN, unpack_check (by decide) Calc.validN⟩
  · exact ⟨unpack Calc.recordO, unpack_check (by decide) Calc.validO⟩
  · exact ⟨unpack Calc.recordP, unpack_check (by decide) Calc.validP⟩
  · exact ⟨unpack Calc.recordQ, unpack_check (by decide) Calc.validQ⟩
  · exact ⟨unpack Calc.recordR, unpack_check (by decide) Calc.validR⟩
  · exact ⟨unpack Calc.recordS, unpack_check (by decide) Calc.validS⟩
  · exact ⟨unpack Calc.recordT, unpack_check (by decide) Calc.validT⟩
  · exact ⟨unpack Calc.recordU, unpack_check (by decide) Calc.validU⟩
  · exact ⟨unpack Calc.recordV, unpack_check (by decide) Calc.validV⟩
  · exact ⟨unpack Calc.recordW, unpack_check (by decide) Calc.validW⟩
  · exact ⟨unpack Calc.recordX, unpack_check (by decide) Calc.validX⟩
  · exact ⟨unpack Calc.recordY, unpack_check (by decide) Calc.validY⟩
  · exact ⟨unpack Calc.recordZ, unpack_check (by decide) Calc.validZ⟩
  · exact ⟨unpack Calc.recordAA, unpack_check (by decide) Calc.validAA⟩
  · exact ⟨unpack Calc.recordAB, unpack_check (by decide) Calc.validAB⟩
  · exact ⟨unpack Calc.recordAC, unpack_check (by decide) Calc.validAC⟩

theorem fare {M x : ℕ} (hm : Supported M) (hl : 650 ≤ x + M/2) (hu : x + M/2 ≤ 920) :
    Delayed.Fare M x ((base M x : ℝ) / 2^72) ((drift M x : ℝ) / 2^72) := by
  obtain ⟨r,h⟩ := covered hm
  have H := from_record Delayed.Fare.of_sums hm h hl hu
  rwa [show offset M (x + M/2) = x by unfold offset; omega] at H

end CollatzLocal.Narrow.Suffix
end
