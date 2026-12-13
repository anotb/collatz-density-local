module

public import Level.Descent.Coupling.Compression
public import Level.Descent.Coupling.Mass
public import Level.Descent.Coupling.Packing
public import Level.Descent.Coupling.Extremes
public import Level.Descent.Coupling.Holding
public import Level.Descent.Coupling.Ties

/-! # Estimates used for compression and recovery -/

@[expose] public section

namespace Fuse
open Finset

theorem estimates : Bounds := ⟨valid_push,mass_step,mass_fair,packing⟩

end Fuse
end
