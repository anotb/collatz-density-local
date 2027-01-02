module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead
public import FanTwinQuadC0At25
import all FanTwinQuadC0At25

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v00t37 : Nat → Nat := quadRow% "p0s0t37.bin"
public noncomputable def v01t37 : Nat → Nat := quadRow% "p0s1t37.bin"
public noncomputable def v00t38 : Nat → Nat := quadRow% "p0s0t38.bin"
public noncomputable def v01t38 : Nat → Nat := quadRow% "p0s1t38.bin"
public noncomputable def v00t39 : Nat → Nat := quadRow% "p0s0t39.bin"
public noncomputable def v01t39 : Nat → Nat := quadRow% "p0s1t39.bin"
public noncomputable def v00t40 : Nat → Nat := quadRow% "p0s0t40.bin"
public noncomputable def v01t40 : Nat → Nat := quadRow% "p0s1t40.bin"
public noncomputable def v00t41 : Nat → Nat := quadRow% "p0s0t41.bin"
public noncomputable def v01t41 : Nat → Nat := quadRow% "p0s1t41.bin"
public noncomputable def v00t42 : Nat → Nat := quadRow% "p0s0t42.bin"
public noncomputable def v01t42 : Nat → Nat := quadRow% "p0s1t42.bin"
public noncomputable def v00t43 : Nat → Nat := quadRow% "p0s0t43.bin"
public noncomputable def v01t43 : Nat → Nat := quadRow% "p0s1t43.bin"
public noncomputable def v00t44 : Nat → Nat := quadRow% "p0s0t44.bin"
public noncomputable def v01t44 : Nat → Nat := quadRow% "p0s1t44.bin"
public noncomputable def v00t45 : Nat → Nat := quadRow% "p0s0t45.bin"
public noncomputable def v01t45 : Nat → Nat := quadRow% "p0s1t45.bin"
public noncomputable def v00t46 : Nat → Nat := quadRow% "p0s0t46.bin"
public noncomputable def v01t46 : Nat → Nat := quadRow% "p0s1t46.bin"
public noncomputable def v00t47 : Nat → Nat := quadRow% "p0s0t47.bin"
public noncomputable def v01t47 : Nat → Nat := quadRow% "p0s1t47.bin"
public noncomputable def v00t48 : Nat → Nat := quadRow% "p0s0t48.bin"
public noncomputable def v01t48 : Nat → Nat := quadRow% "p0s1t48.bin"

namespace Raw

private theorem h37f0r0 : sweep 36 (prev false 36 (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) false) (prev false 36 (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) true) v00t37 (peak false) 0 243 = true := by
  decide +kernel


private theorem h37f1r0 : sweep 36 (prev false 36 (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) true) (prev false 36 (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) false) v01t37 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t37 : Good false 36 (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) (v00t37, v01t37) :=
  ⟨(piece h37f0r0),
   (piece h37f1r0)⟩

#print axioms c0t37


private theorem h38f0r0 : sweep 37 (prev false 37 (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) false) (prev false 37 (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) true) v00t38 (peak false) 0 243 = true := by
  decide +kernel


private theorem h38f1r0 : sweep 37 (prev false 37 (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) true) (prev false 37 (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) false) v01t38 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t38 : Good false 37 (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) (v00t38, v01t38) :=
  ⟨(piece h38f0r0),
   (piece h38f1r0)⟩

#print axioms c0t38


private theorem h39f0r0 : sweep 38 (prev false 38 (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) false) (prev false 38 (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) true) v00t39 (peak false) 0 243 = true := by
  decide +kernel


private theorem h39f1r0 : sweep 38 (prev false 38 (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) true) (prev false 38 (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) false) v01t39 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t39 : Good false 38 (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) (v00t39, v01t39) :=
  ⟨(piece h39f0r0),
   (piece h39f1r0)⟩

#print axioms c0t39


private theorem h40f0r0 : sweep 39 (prev false 39 (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) false) (prev false 39 (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) true) v00t40 (peak false) 0 243 = true := by
  decide +kernel


private theorem h40f1r0 : sweep 39 (prev false 39 (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) true) (prev false 39 (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) false) v01t40 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t40 : Good false 39 (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) (v00t40, v01t40) :=
  ⟨(piece h40f0r0),
   (piece h40f1r0)⟩

#print axioms c0t40


private theorem h41f0r0 : sweep 40 (prev false 40 (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) false) (prev false 40 (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) true) v00t41 (peak false) 0 243 = true := by
  decide +kernel


private theorem h41f1r0 : sweep 40 (prev false 40 (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) true) (prev false 40 (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) false) v01t41 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t41 : Good false 40 (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) (v00t41, v01t41) :=
  ⟨(piece h41f0r0),
   (piece h41f1r0)⟩

#print axioms c0t41


private theorem h42f0r0 : sweep 41 (prev false 41 (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) false) (prev false 41 (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) true) v00t42 (peak false) 0 243 = true := by
  decide +kernel


private theorem h42f1r0 : sweep 41 (prev false 41 (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) true) (prev false 41 (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) false) v01t42 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t42 : Good false 41 (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) (v00t42, v01t42) :=
  ⟨(piece h42f0r0),
   (piece h42f1r0)⟩

#print axioms c0t42


private theorem h43f0r0 : sweep 42 (prev false 42 (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) false) (prev false 42 (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) true) v00t43 (peak false) 0 243 = true := by
  decide +kernel


private theorem h43f1r0 : sweep 42 (prev false 42 (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) true) (prev false 42 (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) false) v01t43 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t43 : Good false 42 (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) (v00t43, v01t43) :=
  ⟨(piece h43f0r0),
   (piece h43f1r0)⟩

#print axioms c0t43


private theorem h44f0r0 : sweep 43 (prev false 43 (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) false) (prev false 43 (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) true) v00t44 (peak false) 0 243 = true := by
  decide +kernel


private theorem h44f1r0 : sweep 43 (prev false 43 (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) true) (prev false 43 (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) false) v01t44 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t44 : Good false 43 (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) (v00t44, v01t44) :=
  ⟨(piece h44f0r0),
   (piece h44f1r0)⟩

#print axioms c0t44


private theorem h45f0r0 : sweep 44 (prev false 44 (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) false) (prev false 44 (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) true) v00t45 (peak false) 0 243 = true := by
  decide +kernel


private theorem h45f1r0 : sweep 44 (prev false 44 (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) true) (prev false 44 (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) false) v01t45 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t45 : Good false 44 (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) (v00t45, v01t45) :=
  ⟨(piece h45f0r0),
   (piece h45f1r0)⟩

#print axioms c0t45


private theorem h46f0r0 : sweep 45 (prev false 45 (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) false) (prev false 45 (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) true) v00t46 (peak false) 0 243 = true := by
  decide +kernel


private theorem h46f1r0 : sweep 45 (prev false 45 (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) true) (prev false 45 (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) false) v01t46 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t46 : Good false 45 (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) (v00t46, v01t46) :=
  ⟨(piece h46f0r0),
   (piece h46f1r0)⟩

#print axioms c0t46


private theorem h47f0r0 : sweep 46 (prev false 46 (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) false) (prev false 46 (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) true) v00t47 (peak false) 0 243 = true := by
  decide +kernel


private theorem h47f1r0 : sweep 46 (prev false 46 (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) true) (prev false 46 (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) false) v01t47 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t47 : Good false 46 (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) (v00t47, v01t47) :=
  ⟨(piece h47f0r0),
   (piece h47f1r0)⟩

#print axioms c0t47


private theorem h48f0r0 : sweep 47 (prev false 47 (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) false) (prev false 47 (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) true) v00t48 (peak false) 0 243 = true := by
  decide +kernel


private theorem h48f1r0 : sweep 47 (prev false 47 (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) true) (prev false 47 (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) false) v01t48 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t48 : Good false 47 (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) (v00t48, v01t48) :=
  ⟨(piece h48f0r0),
   (piece h48f1r0)⟩

#print axioms c0t48

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
