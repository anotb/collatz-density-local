module

public import Level.Count.Transform.BridgeEight
public import Level.Count.Estimate.TwinClaimAnchorA
public import Level.Count.Anchor.TestBRPart
public import Level.Count.Anchor.TestBZPart
public import Level.Count.Anchor.TestCHPart
public import Level.Count.Anchor.TestCPPart
public import Level.Count.Anchor.TestCXPart
public import Level.Count.Anchor.TestDFPart
public import Level.Count.Anchor.TestDNPart
public import Level.Count.Anchor.TestDVPart
public import Level.Count.Anchor.TestEDPart
public import Level.Count.Anchor.TestELPart
public import Level.Count.Anchor.TestETPart
public import Level.Count.Anchor.TestFBPart
public import Level.Count.Anchor.TestFJPart
public import Level.Count.Anchor.TestFRPart
public import Level.Count.Anchor.TestFZPart
public import Level.Count.Anchor.TestGHPart
public import Level.Count.Anchor.TestGPPart
public import Level.Count.Anchor.TestGXPart
public import Level.Count.Anchor.TestHFPart

/-!
# The twenty estimates used for interpolation

Each bound supplies eight consecutive binary shifts.
The small numerator and large angle cases are handled separately.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim

theorem eight : Bridge.Eight := by
  intro k hk
  interval_cases k
  · exact spot61
  · exact spot69
  · exact spot77
  · exact spot85
  · exact spot93
  · exact spot101
  · exact spot109
  · exact spot117
  · exact spot125
  · exact spot133
  · exact spot141
  · exact spot149
  · exact spot157
  · exact spot165
  · exact spot173
  · exact spot181
  · exact spot189
  · exact spot197
  · exact spot205
  · exact spot213

end CollatzLocal.Narrow.TwinClaim
end
