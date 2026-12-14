module

public import Level.Count.Forecast.NativeVerifyA
public import Level.Count.Forecast.NativeVerifyB
public import Level.Count.Forecast.NativeVerifyC
public import Level.Count.Forecast.NativeVerifyD
public import Level.Count.Forecast.NativeVerifyE
public import Level.Count.Forecast.NativeVerifyF
public import Level.Count.Forecast.NativeVerifyG
public import Level.Count.Forecast.NativeVerifyH
public import Level.Count.Forecast.NativeVerifyI
public import Level.Count.Forecast.NativeVerifyJ

/-! A single verified grid assembled from the ten consecutive blocks. -/

@[expose] public section
namespace CollatzLocal.Narrow.NativeGrid

theorem verified : Verified tape where
  outer := checked_ends
  inner := fun i hi =>
    (Checked.join (Checked.join (Checked.join partA
    partB)
    (Checked.join partC
    (Checked.join partD
    partE)))
    (Checked.join (Checked.join partF
    partG)
    (Checked.join partH
    (Checked.join partI
    partJ)))) i (Nat.zero_le i) hi

end CollatzLocal.Narrow.NativeGrid
end
