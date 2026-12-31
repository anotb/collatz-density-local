module

public import Level.Five.GateDownFuseCompression
public import Level.Five.GateDownFuseMass
public import Level.Five.GateDownFusePacking
public import Level.Five.GateDownFuseExtremes
public import Level.Five.GateDownFuseHolding
public import Level.Five.GateDownFuseTies

/-! # Estimates used for compression and recovery -/

@[expose] public section

namespace Fuse
open Finset

theorem estimates : Bounds := ⟨valid_push,mass_step,mass_fair,packing⟩

end Fuse
end
