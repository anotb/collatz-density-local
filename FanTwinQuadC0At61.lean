module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead
public import FanTwinQuadC0At49
import all FanTwinQuadC0At49

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v00t61 : Nat → Nat := quadRow% "p0s0t61.bin"
public noncomputable def v01t61 : Nat → Nat := quadRow% "p0s1t61.bin"
public noncomputable def v00t62 : Nat → Nat := quadRow% "p0s0t62.bin"
public noncomputable def v01t62 : Nat → Nat := quadRow% "p0s1t62.bin"
public noncomputable def v00t63 : Nat → Nat := quadRow% "p0s0t63.bin"
public noncomputable def v01t63 : Nat → Nat := quadRow% "p0s1t63.bin"
public noncomputable def v00t64 : Nat → Nat := quadRow% "p0s0t64.bin"
public noncomputable def v01t64 : Nat → Nat := quadRow% "p0s1t64.bin"
public noncomputable def v00t65 : Nat → Nat := quadRow% "p0s0t65.bin"
public noncomputable def v01t65 : Nat → Nat := quadRow% "p0s1t65.bin"
public noncomputable def v00t66 : Nat → Nat := quadRow% "p0s0t66.bin"
public noncomputable def v01t66 : Nat → Nat := quadRow% "p0s1t66.bin"
public noncomputable def v00t67 : Nat → Nat := quadRow% "p0s0t67.bin"
public noncomputable def v01t67 : Nat → Nat := quadRow% "p0s1t67.bin"
public noncomputable def v00t68 : Nat → Nat := quadRow% "p0s0t68.bin"
public noncomputable def v01t68 : Nat → Nat := quadRow% "p0s1t68.bin"
public noncomputable def v00t69 : Nat → Nat := quadRow% "p0s0t69.bin"
public noncomputable def v01t69 : Nat → Nat := quadRow% "p0s1t69.bin"
public noncomputable def v00t70 : Nat → Nat := quadRow% "p0s0t70.bin"
public noncomputable def v01t70 : Nat → Nat := quadRow% "p0s1t70.bin"
public noncomputable def v00t71 : Nat → Nat := quadRow% "p0s0t71.bin"
public noncomputable def v01t71 : Nat → Nat := quadRow% "p0s1t71.bin"

namespace Raw

private theorem h61f0r0 : sweep 60 (prev false 60 (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) false) (prev false 60 (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) true) v00t61 (peak false) 0 243 = true := by
  decide +kernel


private theorem h61f1r0 : sweep 60 (prev false 60 (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) true) (prev false 60 (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) false) v01t61 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t61 : Good false 60 (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) (v00t61, v01t61) :=
  ⟨(piece h61f0r0),
   (piece h61f1r0)⟩

#print axioms c0t61


private theorem h62f0r0 : sweep 61 (prev false 61 (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) false) (prev false 61 (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) true) v00t62 (peak false) 0 243 = true := by
  decide +kernel


private theorem h62f1r0 : sweep 61 (prev false 61 (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) true) (prev false 61 (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) false) v01t62 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t62 : Good false 61 (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) (v00t62, v01t62) :=
  ⟨(piece h62f0r0),
   (piece h62f1r0)⟩

#print axioms c0t62


private theorem h63f0r0 : sweep 62 (prev false 62 (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) false) (prev false 62 (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) true) v00t63 (peak false) 0 243 = true := by
  decide +kernel


private theorem h63f1r0 : sweep 62 (prev false 62 (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) true) (prev false 62 (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) false) v01t63 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t63 : Good false 62 (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) (v00t63, v01t63) :=
  ⟨(piece h63f0r0),
   (piece h63f1r0)⟩

#print axioms c0t63


private theorem h64f0r0 : sweep 63 (prev false 63 (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) false) (prev false 63 (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) true) v00t64 (peak false) 0 243 = true := by
  decide +kernel


private theorem h64f1r0 : sweep 63 (prev false 63 (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) true) (prev false 63 (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) false) v01t64 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t64 : Good false 63 (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) (v00t64, v01t64) :=
  ⟨(piece h64f0r0),
   (piece h64f1r0)⟩

#print axioms c0t64


private theorem h65f0r0 : sweep 64 (prev false 64 (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) false) (prev false 64 (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) true) v00t65 (peak false) 0 243 = true := by
  decide +kernel


private theorem h65f1r0 : sweep 64 (prev false 64 (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) true) (prev false 64 (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) false) v01t65 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t65 : Good false 64 (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) (v00t65, v01t65) :=
  ⟨(piece h65f0r0),
   (piece h65f1r0)⟩

#print axioms c0t65


private theorem h66f0r0 : sweep 65 (prev false 65 (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) false) (prev false 65 (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) true) v00t66 (peak false) 0 243 = true := by
  decide +kernel


private theorem h66f1r0 : sweep 65 (prev false 65 (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) true) (prev false 65 (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) false) v01t66 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t66 : Good false 65 (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) (v00t66, v01t66) :=
  ⟨(piece h66f0r0),
   (piece h66f1r0)⟩

#print axioms c0t66


private theorem h67f0r0 : sweep 66 (prev false 66 (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) false) (prev false 66 (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) true) v00t67 (peak false) 0 243 = true := by
  decide +kernel


private theorem h67f1r0 : sweep 66 (prev false 66 (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) true) (prev false 66 (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) false) v01t67 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t67 : Good false 66 (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) (v00t67, v01t67) :=
  ⟨(piece h67f0r0),
   (piece h67f1r0)⟩

#print axioms c0t67


private theorem h68f0r0 : sweep 67 (prev false 67 (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) false) (prev false 67 (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) true) v00t68 (peak false) 0 243 = true := by
  decide +kernel


private theorem h68f1r0 : sweep 67 (prev false 67 (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) true) (prev false 67 (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) false) v01t68 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t68 : Good false 67 (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) (v00t68, v01t68) :=
  ⟨(piece h68f0r0),
   (piece h68f1r0)⟩

#print axioms c0t68


private theorem h69f0r0 : sweep 68 (prev false 68 (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) false) (prev false 68 (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) true) v00t69 (peak false) 0 243 = true := by
  decide +kernel


private theorem h69f1r0 : sweep 68 (prev false 68 (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) true) (prev false 68 (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) false) v01t69 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t69 : Good false 68 (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) (v00t69, v01t69) :=
  ⟨(piece h69f0r0),
   (piece h69f1r0)⟩

#print axioms c0t69


private theorem h70f0r0 : sweep 69 (prev false 69 (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) false) (prev false 69 (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) true) v00t70 (peak false) 0 243 = true := by
  decide +kernel


private theorem h70f1r0 : sweep 69 (prev false 69 (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) true) (prev false 69 (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) false) v01t70 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t70 : Good false 69 (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) (v00t70, v01t70) :=
  ⟨(piece h70f0r0),
   (piece h70f1r0)⟩

#print axioms c0t70


private theorem h71f0r0 : sweep 70 (prev false 70 (v00t70, v01t70) (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) false) (prev false 70 (v00t70, v01t70) (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) true) v00t71 (peak false) 0 243 = true := by
  decide +kernel


private theorem h71f1r0 : sweep 70 (prev false 70 (v00t70, v01t70) (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) true) (prev false 70 (v00t70, v01t70) (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) false) v01t71 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t71 : Good false 70 (v00t70, v01t70) (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) (v00t71, v01t71) :=
  ⟨(piece h71f0r0),
   (piece h71f1r0)⟩

#print axioms c0t71

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
