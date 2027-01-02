module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead
public import FanTwinQuadC1At25
import all FanTwinQuadC1At25

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v10t37 : Nat → Nat := quadRow% "p1s0t37.bin"
public noncomputable def v11t37 : Nat → Nat := quadRow% "p1s1t37.bin"
public noncomputable def v10t38 : Nat → Nat := quadRow% "p1s0t38.bin"
public noncomputable def v11t38 : Nat → Nat := quadRow% "p1s1t38.bin"
public noncomputable def v10t39 : Nat → Nat := quadRow% "p1s0t39.bin"
public noncomputable def v11t39 : Nat → Nat := quadRow% "p1s1t39.bin"
public noncomputable def v10t40 : Nat → Nat := quadRow% "p1s0t40.bin"
public noncomputable def v11t40 : Nat → Nat := quadRow% "p1s1t40.bin"
public noncomputable def v10t41 : Nat → Nat := quadRow% "p1s0t41.bin"
public noncomputable def v11t41 : Nat → Nat := quadRow% "p1s1t41.bin"
public noncomputable def v10t42 : Nat → Nat := quadRow% "p1s0t42.bin"
public noncomputable def v11t42 : Nat → Nat := quadRow% "p1s1t42.bin"
public noncomputable def v10t43 : Nat → Nat := quadRow% "p1s0t43.bin"
public noncomputable def v11t43 : Nat → Nat := quadRow% "p1s1t43.bin"
public noncomputable def v10t44 : Nat → Nat := quadRow% "p1s0t44.bin"
public noncomputable def v11t44 : Nat → Nat := quadRow% "p1s1t44.bin"
public noncomputable def v10t45 : Nat → Nat := quadRow% "p1s0t45.bin"
public noncomputable def v11t45 : Nat → Nat := quadRow% "p1s1t45.bin"
public noncomputable def v10t46 : Nat → Nat := quadRow% "p1s0t46.bin"
public noncomputable def v11t46 : Nat → Nat := quadRow% "p1s1t46.bin"
public noncomputable def v10t47 : Nat → Nat := quadRow% "p1s0t47.bin"
public noncomputable def v11t47 : Nat → Nat := quadRow% "p1s1t47.bin"
public noncomputable def v10t48 : Nat → Nat := quadRow% "p1s0t48.bin"
public noncomputable def v11t48 : Nat → Nat := quadRow% "p1s1t48.bin"

namespace Raw

private theorem h37f0r0 : sweep 36 (prev true 36 (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) false) (prev true 36 (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) true) v10t37 (peak true) 0 243 = true := by
  decide +kernel


private theorem h37f1r0 : sweep 36 (prev true 36 (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) true) (prev true 36 (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) false) v11t37 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t37 : Good true 36 (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) (v10t37, v11t37) :=
  ⟨(piece h37f0r0),
   (piece h37f1r0)⟩

#print axioms c1t37


private theorem h38f0r0 : sweep 37 (prev true 37 (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) false) (prev true 37 (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) true) v10t38 (peak true) 0 243 = true := by
  decide +kernel


private theorem h38f1r0 : sweep 37 (prev true 37 (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) true) (prev true 37 (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) false) v11t38 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t38 : Good true 37 (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) (v10t38, v11t38) :=
  ⟨(piece h38f0r0),
   (piece h38f1r0)⟩

#print axioms c1t38


private theorem h39f0r0 : sweep 38 (prev true 38 (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) false) (prev true 38 (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) true) v10t39 (peak true) 0 243 = true := by
  decide +kernel


private theorem h39f1r0 : sweep 38 (prev true 38 (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) true) (prev true 38 (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) false) v11t39 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t39 : Good true 38 (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) (v10t39, v11t39) :=
  ⟨(piece h39f0r0),
   (piece h39f1r0)⟩

#print axioms c1t39


private theorem h40f0r0 : sweep 39 (prev true 39 (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) false) (prev true 39 (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) true) v10t40 (peak true) 0 243 = true := by
  decide +kernel


private theorem h40f1r0 : sweep 39 (prev true 39 (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) true) (prev true 39 (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) false) v11t40 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t40 : Good true 39 (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) (v10t40, v11t40) :=
  ⟨(piece h40f0r0),
   (piece h40f1r0)⟩

#print axioms c1t40


private theorem h41f0r0 : sweep 40 (prev true 40 (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) false) (prev true 40 (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) true) v10t41 (peak true) 0 243 = true := by
  decide +kernel


private theorem h41f1r0 : sweep 40 (prev true 40 (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) true) (prev true 40 (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) false) v11t41 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t41 : Good true 40 (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) (v10t41, v11t41) :=
  ⟨(piece h41f0r0),
   (piece h41f1r0)⟩

#print axioms c1t41


private theorem h42f0r0 : sweep 41 (prev true 41 (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) false) (prev true 41 (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) true) v10t42 (peak true) 0 243 = true := by
  decide +kernel


private theorem h42f1r0 : sweep 41 (prev true 41 (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) true) (prev true 41 (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) false) v11t42 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t42 : Good true 41 (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) (v10t42, v11t42) :=
  ⟨(piece h42f0r0),
   (piece h42f1r0)⟩

#print axioms c1t42


private theorem h43f0r0 : sweep 42 (prev true 42 (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) false) (prev true 42 (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) true) v10t43 (peak true) 0 243 = true := by
  decide +kernel


private theorem h43f1r0 : sweep 42 (prev true 42 (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) true) (prev true 42 (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) false) v11t43 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t43 : Good true 42 (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) (v10t43, v11t43) :=
  ⟨(piece h43f0r0),
   (piece h43f1r0)⟩

#print axioms c1t43


private theorem h44f0r0 : sweep 43 (prev true 43 (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) false) (prev true 43 (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) true) v10t44 (peak true) 0 243 = true := by
  decide +kernel


private theorem h44f1r0 : sweep 43 (prev true 43 (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) true) (prev true 43 (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) false) v11t44 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t44 : Good true 43 (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) (v10t44, v11t44) :=
  ⟨(piece h44f0r0),
   (piece h44f1r0)⟩

#print axioms c1t44


private theorem h45f0r0 : sweep 44 (prev true 44 (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) false) (prev true 44 (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) true) v10t45 (peak true) 0 243 = true := by
  decide +kernel


private theorem h45f1r0 : sweep 44 (prev true 44 (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) true) (prev true 44 (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) false) v11t45 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t45 : Good true 44 (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) (v10t45, v11t45) :=
  ⟨(piece h45f0r0),
   (piece h45f1r0)⟩

#print axioms c1t45


private theorem h46f0r0 : sweep 45 (prev true 45 (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) false) (prev true 45 (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) true) v10t46 (peak true) 0 243 = true := by
  decide +kernel


private theorem h46f1r0 : sweep 45 (prev true 45 (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) true) (prev true 45 (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) false) v11t46 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t46 : Good true 45 (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) (v10t46, v11t46) :=
  ⟨(piece h46f0r0),
   (piece h46f1r0)⟩

#print axioms c1t46


private theorem h47f0r0 : sweep 46 (prev true 46 (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) false) (prev true 46 (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) true) v10t47 (peak true) 0 243 = true := by
  decide +kernel


private theorem h47f1r0 : sweep 46 (prev true 46 (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) true) (prev true 46 (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) false) v11t47 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t47 : Good true 46 (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) (v10t47, v11t47) :=
  ⟨(piece h47f0r0),
   (piece h47f1r0)⟩

#print axioms c1t47


private theorem h48f0r0 : sweep 47 (prev true 47 (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) false) (prev true 47 (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) true) v10t48 (peak true) 0 243 = true := by
  decide +kernel


private theorem h48f1r0 : sweep 47 (prev true 47 (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) true) (prev true 47 (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) false) v11t48 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t48 : Good true 47 (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) (v10t48, v11t48) :=
  ⟨(piece h48f0r0),
   (piece h48f1r0)⟩

#print axioms c1t48

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
