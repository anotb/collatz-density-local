module
public import FanTwinPackGuard
public import FanTwinPackProof0
public import FanTwinPackProof1

/-! The two signed envelopes after 71 transitions, for every trit unit. -/
public section
namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack

theorem bound (sg flip : Bool) (x : ℕ) (hx : x%3 ≠ 0) :
    logical sg 71 flip x ≤ peak sg := by
  cases sg
  · exact from_proof Raw.paid0 flip x hx
  · exact from_proof Raw.paid1 flip x hx

#print axioms bound
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
end
