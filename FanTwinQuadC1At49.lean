module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead
public import FanTwinQuadC1At37
import all FanTwinQuadC1At37

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v10t49 : Nat → Nat := quadRow% "p1s0t49.bin"
public noncomputable def v11t49 : Nat → Nat := quadRow% "p1s1t49.bin"
public noncomputable def v10t50 : Nat → Nat := quadRow% "p1s0t50.bin"
public noncomputable def v11t50 : Nat → Nat := quadRow% "p1s1t50.bin"
public noncomputable def v10t51 : Nat → Nat := quadRow% "p1s0t51.bin"
public noncomputable def v11t51 : Nat → Nat := quadRow% "p1s1t51.bin"
public noncomputable def v10t52 : Nat → Nat := quadRow% "p1s0t52.bin"
public noncomputable def v11t52 : Nat → Nat := quadRow% "p1s1t52.bin"
public noncomputable def v10t53 : Nat → Nat := quadRow% "p1s0t53.bin"
public noncomputable def v11t53 : Nat → Nat := quadRow% "p1s1t53.bin"
public noncomputable def v10t54 : Nat → Nat := quadRow% "p1s0t54.bin"
public noncomputable def v11t54 : Nat → Nat := quadRow% "p1s1t54.bin"
public noncomputable def v10t55 : Nat → Nat := quadRow% "p1s0t55.bin"
public noncomputable def v11t55 : Nat → Nat := quadRow% "p1s1t55.bin"
public noncomputable def v10t56 : Nat → Nat := quadRow% "p1s0t56.bin"
public noncomputable def v11t56 : Nat → Nat := quadRow% "p1s1t56.bin"
public noncomputable def v10t57 : Nat → Nat := quadRow% "p1s0t57.bin"
public noncomputable def v11t57 : Nat → Nat := quadRow% "p1s1t57.bin"
public noncomputable def v10t58 : Nat → Nat := quadRow% "p1s0t58.bin"
public noncomputable def v11t58 : Nat → Nat := quadRow% "p1s1t58.bin"
public noncomputable def v10t59 : Nat → Nat := quadRow% "p1s0t59.bin"
public noncomputable def v11t59 : Nat → Nat := quadRow% "p1s1t59.bin"
public noncomputable def v10t60 : Nat → Nat := quadRow% "p1s0t60.bin"
public noncomputable def v11t60 : Nat → Nat := quadRow% "p1s1t60.bin"

namespace Raw

private theorem h49f0r0 : sweep 48 (prev true 48 (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) false) (prev true 48 (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) true) v10t49 (peak true) 0 243 = true := by
  decide +kernel


private theorem h49f1r0 : sweep 48 (prev true 48 (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) true) (prev true 48 (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) false) v11t49 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t49 : Good true 48 (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) (v10t49, v11t49) :=
  ⟨(piece h49f0r0),
   (piece h49f1r0)⟩

#print axioms c1t49


private theorem h50f0r0 : sweep 49 (prev true 49 (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) false) (prev true 49 (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) true) v10t50 (peak true) 0 243 = true := by
  decide +kernel


private theorem h50f1r0 : sweep 49 (prev true 49 (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) true) (prev true 49 (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) false) v11t50 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t50 : Good true 49 (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) (v10t50, v11t50) :=
  ⟨(piece h50f0r0),
   (piece h50f1r0)⟩

#print axioms c1t50


private theorem h51f0r0 : sweep 50 (prev true 50 (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) false) (prev true 50 (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) true) v10t51 (peak true) 0 243 = true := by
  decide +kernel


private theorem h51f1r0 : sweep 50 (prev true 50 (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) true) (prev true 50 (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) false) v11t51 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t51 : Good true 50 (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) (v10t51, v11t51) :=
  ⟨(piece h51f0r0),
   (piece h51f1r0)⟩

#print axioms c1t51


private theorem h52f0r0 : sweep 51 (prev true 51 (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) false) (prev true 51 (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) true) v10t52 (peak true) 0 243 = true := by
  decide +kernel


private theorem h52f1r0 : sweep 51 (prev true 51 (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) true) (prev true 51 (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) false) v11t52 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t52 : Good true 51 (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) (v10t52, v11t52) :=
  ⟨(piece h52f0r0),
   (piece h52f1r0)⟩

#print axioms c1t52


private theorem h53f0r0 : sweep 52 (prev true 52 (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) false) (prev true 52 (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) true) v10t53 (peak true) 0 243 = true := by
  decide +kernel


private theorem h53f1r0 : sweep 52 (prev true 52 (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) true) (prev true 52 (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) false) v11t53 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t53 : Good true 52 (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) (v10t53, v11t53) :=
  ⟨(piece h53f0r0),
   (piece h53f1r0)⟩

#print axioms c1t53


private theorem h54f0r0 : sweep 53 (prev true 53 (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) false) (prev true 53 (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) true) v10t54 (peak true) 0 243 = true := by
  decide +kernel


private theorem h54f1r0 : sweep 53 (prev true 53 (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) true) (prev true 53 (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) false) v11t54 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t54 : Good true 53 (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) (v10t54, v11t54) :=
  ⟨(piece h54f0r0),
   (piece h54f1r0)⟩

#print axioms c1t54


private theorem h55f0r0 : sweep 54 (prev true 54 (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) false) (prev true 54 (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) true) v10t55 (peak true) 0 243 = true := by
  decide +kernel


private theorem h55f1r0 : sweep 54 (prev true 54 (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) true) (prev true 54 (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) false) v11t55 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t55 : Good true 54 (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) (v10t55, v11t55) :=
  ⟨(piece h55f0r0),
   (piece h55f1r0)⟩

#print axioms c1t55


private theorem h56f0r0 : sweep 55 (prev true 55 (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) false) (prev true 55 (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) true) v10t56 (peak true) 0 243 = true := by
  decide +kernel


private theorem h56f1r0 : sweep 55 (prev true 55 (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) true) (prev true 55 (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) false) v11t56 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t56 : Good true 55 (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) (v10t56, v11t56) :=
  ⟨(piece h56f0r0),
   (piece h56f1r0)⟩

#print axioms c1t56


private theorem h57f0r0 : sweep 56 (prev true 56 (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) false) (prev true 56 (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) true) v10t57 (peak true) 0 243 = true := by
  decide +kernel


private theorem h57f1r0 : sweep 56 (prev true 56 (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) true) (prev true 56 (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) false) v11t57 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t57 : Good true 56 (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) (v10t57, v11t57) :=
  ⟨(piece h57f0r0),
   (piece h57f1r0)⟩

#print axioms c1t57


private theorem h58f0r0 : sweep 57 (prev true 57 (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) false) (prev true 57 (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) true) v10t58 (peak true) 0 243 = true := by
  decide +kernel


private theorem h58f1r0 : sweep 57 (prev true 57 (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) true) (prev true 57 (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) false) v11t58 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t58 : Good true 57 (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) (v10t58, v11t58) :=
  ⟨(piece h58f0r0),
   (piece h58f1r0)⟩

#print axioms c1t58


private theorem h59f0r0 : sweep 58 (prev true 58 (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) false) (prev true 58 (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) true) v10t59 (peak true) 0 243 = true := by
  decide +kernel


private theorem h59f1r0 : sweep 58 (prev true 58 (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) true) (prev true 58 (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) false) v11t59 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t59 : Good true 58 (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) (v10t59, v11t59) :=
  ⟨(piece h59f0r0),
   (piece h59f1r0)⟩

#print axioms c1t59


private theorem h60f0r0 : sweep 59 (prev true 59 (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) false) (prev true 59 (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) true) v10t60 (peak true) 0 243 = true := by
  decide +kernel


private theorem h60f1r0 : sweep 59 (prev true 59 (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) true) (prev true 59 (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) false) v11t60 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t60 : Good true 59 (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) (v10t60, v11t60) :=
  ⟨(piece h60f0r0),
   (piece h60f1r0)⟩

#print axioms c1t60

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
