module

public import Level.Count.Forecast.NativeClockSum
public import Level.Count.Forecast.NativeClockSurvival

@[expose] public section

namespace CollatzLocal.Narrow

/-- Lower probabilities for the joint clock, including the second waiting window. -/
theorem nativeJoint_ge {j : ℕ} (h : 41 ≤ j) (h' : j ≤ 400) :
    (nativeFloor j : ℝ) / 100000 ≤ nativeJoint j (nativeCut j) :=
  ClockConvolution.joint_of_weight nativeWeight_le h h'

end CollatzLocal.Narrow
end
