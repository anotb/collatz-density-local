module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead
public import FanTwinQuadC1At49
import all FanTwinQuadC1At49

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v10t61 : Nat → Nat := quadRow% "p1s0t61.bin"
public noncomputable def v11t61 : Nat → Nat := quadRow% "p1s1t61.bin"
public noncomputable def v10t62 : Nat → Nat := quadRow% "p1s0t62.bin"
public noncomputable def v11t62 : Nat → Nat := quadRow% "p1s1t62.bin"
public noncomputable def v10t63 : Nat → Nat := quadRow% "p1s0t63.bin"
public noncomputable def v11t63 : Nat → Nat := quadRow% "p1s1t63.bin"
public noncomputable def v10t64 : Nat → Nat := quadRow% "p1s0t64.bin"
public noncomputable def v11t64 : Nat → Nat := quadRow% "p1s1t64.bin"
public noncomputable def v10t65 : Nat → Nat := quadRow% "p1s0t65.bin"
public noncomputable def v11t65 : Nat → Nat := quadRow% "p1s1t65.bin"
public noncomputable def v10t66 : Nat → Nat := quadRow% "p1s0t66.bin"
public noncomputable def v11t66 : Nat → Nat := quadRow% "p1s1t66.bin"
public noncomputable def v10t67 : Nat → Nat := quadRow% "p1s0t67.bin"
public noncomputable def v11t67 : Nat → Nat := quadRow% "p1s1t67.bin"
public noncomputable def v10t68 : Nat → Nat := quadRow% "p1s0t68.bin"
public noncomputable def v11t68 : Nat → Nat := quadRow% "p1s1t68.bin"
public noncomputable def v10t69 : Nat → Nat := quadRow% "p1s0t69.bin"
public noncomputable def v11t69 : Nat → Nat := quadRow% "p1s1t69.bin"
public noncomputable def v10t70 : Nat → Nat := quadRow% "p1s0t70.bin"
public noncomputable def v11t70 : Nat → Nat := quadRow% "p1s1t70.bin"
public noncomputable def v10t71 : Nat → Nat := quadRow% "p1s0t71.bin"
public noncomputable def v11t71 : Nat → Nat := quadRow% "p1s1t71.bin"

namespace Raw

private theorem h61f0r0 : sweep 60 (prev true 60 (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) false) (prev true 60 (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) true) v10t61 (peak true) 0 243 = true := by
  decide +kernel


private theorem h61f1r0 : sweep 60 (prev true 60 (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) true) (prev true 60 (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) false) v11t61 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t61 : Good true 60 (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) (v10t61, v11t61) :=
  ⟨(piece h61f0r0),
   (piece h61f1r0)⟩

#print axioms c1t61


private theorem h62f0r0 : sweep 61 (prev true 61 (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) false) (prev true 61 (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) true) v10t62 (peak true) 0 243 = true := by
  decide +kernel


private theorem h62f1r0 : sweep 61 (prev true 61 (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) true) (prev true 61 (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) false) v11t62 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t62 : Good true 61 (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) (v10t62, v11t62) :=
  ⟨(piece h62f0r0),
   (piece h62f1r0)⟩

#print axioms c1t62


private theorem h63f0r0 : sweep 62 (prev true 62 (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) false) (prev true 62 (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) true) v10t63 (peak true) 0 243 = true := by
  decide +kernel


private theorem h63f1r0 : sweep 62 (prev true 62 (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) true) (prev true 62 (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) false) v11t63 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t63 : Good true 62 (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) (v10t63, v11t63) :=
  ⟨(piece h63f0r0),
   (piece h63f1r0)⟩

#print axioms c1t63


private theorem h64f0r0 : sweep 63 (prev true 63 (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) false) (prev true 63 (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) true) v10t64 (peak true) 0 243 = true := by
  decide +kernel


private theorem h64f1r0 : sweep 63 (prev true 63 (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) true) (prev true 63 (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) false) v11t64 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t64 : Good true 63 (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) (v10t64, v11t64) :=
  ⟨(piece h64f0r0),
   (piece h64f1r0)⟩

#print axioms c1t64


private theorem h65f0r0 : sweep 64 (prev true 64 (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) false) (prev true 64 (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) true) v10t65 (peak true) 0 243 = true := by
  decide +kernel


private theorem h65f1r0 : sweep 64 (prev true 64 (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) true) (prev true 64 (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) false) v11t65 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t65 : Good true 64 (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) (v10t65, v11t65) :=
  ⟨(piece h65f0r0),
   (piece h65f1r0)⟩

#print axioms c1t65


private theorem h66f0r0 : sweep 65 (prev true 65 (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) false) (prev true 65 (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) true) v10t66 (peak true) 0 243 = true := by
  decide +kernel


private theorem h66f1r0 : sweep 65 (prev true 65 (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) true) (prev true 65 (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) false) v11t66 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t66 : Good true 65 (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) (v10t66, v11t66) :=
  ⟨(piece h66f0r0),
   (piece h66f1r0)⟩

#print axioms c1t66


private theorem h67f0r0 : sweep 66 (prev true 66 (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) false) (prev true 66 (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) true) v10t67 (peak true) 0 243 = true := by
  decide +kernel


private theorem h67f1r0 : sweep 66 (prev true 66 (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) true) (prev true 66 (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) false) v11t67 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t67 : Good true 66 (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) (v10t67, v11t67) :=
  ⟨(piece h67f0r0),
   (piece h67f1r0)⟩

#print axioms c1t67


private theorem h68f0r0 : sweep 67 (prev true 67 (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) false) (prev true 67 (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) true) v10t68 (peak true) 0 243 = true := by
  decide +kernel


private theorem h68f1r0 : sweep 67 (prev true 67 (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) true) (prev true 67 (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) false) v11t68 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t68 : Good true 67 (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) (v10t68, v11t68) :=
  ⟨(piece h68f0r0),
   (piece h68f1r0)⟩

#print axioms c1t68


private theorem h69f0r0 : sweep 68 (prev true 68 (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) false) (prev true 68 (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) true) v10t69 (peak true) 0 243 = true := by
  decide +kernel


private theorem h69f1r0 : sweep 68 (prev true 68 (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) true) (prev true 68 (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) false) v11t69 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t69 : Good true 68 (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) (v10t69, v11t69) :=
  ⟨(piece h69f0r0),
   (piece h69f1r0)⟩

#print axioms c1t69


private theorem h70f0r0 : sweep 69 (prev true 69 (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) false) (prev true 69 (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) true) v10t70 (peak true) 0 243 = true := by
  decide +kernel


private theorem h70f1r0 : sweep 69 (prev true 69 (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) true) (prev true 69 (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) false) v11t70 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t70 : Good true 69 (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) (v10t70, v11t70) :=
  ⟨(piece h70f0r0),
   (piece h70f1r0)⟩

#print axioms c1t70


private theorem h71f0r0 : sweep 70 (prev true 70 (v10t70, v11t70) (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) false) (prev true 70 (v10t70, v11t70) (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) true) v10t71 (peak true) 0 243 = true := by
  decide +kernel


private theorem h71f1r0 : sweep 70 (prev true 70 (v10t70, v11t70) (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) true) (prev true 70 (v10t70, v11t70) (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) false) v11t71 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t71 : Good true 70 (v10t70, v11t70) (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) (v10t71, v11t71) :=
  ⟨(piece h71f0r0),
   (piece h71f1r0)⟩

#print axioms c1t71

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
