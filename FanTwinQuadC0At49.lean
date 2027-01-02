module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead
public import FanTwinQuadC0At37
import all FanTwinQuadC0At37

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v00t49 : Nat → Nat := quadRow% "p0s0t49.bin"
public noncomputable def v01t49 : Nat → Nat := quadRow% "p0s1t49.bin"
public noncomputable def v00t50 : Nat → Nat := quadRow% "p0s0t50.bin"
public noncomputable def v01t50 : Nat → Nat := quadRow% "p0s1t50.bin"
public noncomputable def v00t51 : Nat → Nat := quadRow% "p0s0t51.bin"
public noncomputable def v01t51 : Nat → Nat := quadRow% "p0s1t51.bin"
public noncomputable def v00t52 : Nat → Nat := quadRow% "p0s0t52.bin"
public noncomputable def v01t52 : Nat → Nat := quadRow% "p0s1t52.bin"
public noncomputable def v00t53 : Nat → Nat := quadRow% "p0s0t53.bin"
public noncomputable def v01t53 : Nat → Nat := quadRow% "p0s1t53.bin"
public noncomputable def v00t54 : Nat → Nat := quadRow% "p0s0t54.bin"
public noncomputable def v01t54 : Nat → Nat := quadRow% "p0s1t54.bin"
public noncomputable def v00t55 : Nat → Nat := quadRow% "p0s0t55.bin"
public noncomputable def v01t55 : Nat → Nat := quadRow% "p0s1t55.bin"
public noncomputable def v00t56 : Nat → Nat := quadRow% "p0s0t56.bin"
public noncomputable def v01t56 : Nat → Nat := quadRow% "p0s1t56.bin"
public noncomputable def v00t57 : Nat → Nat := quadRow% "p0s0t57.bin"
public noncomputable def v01t57 : Nat → Nat := quadRow% "p0s1t57.bin"
public noncomputable def v00t58 : Nat → Nat := quadRow% "p0s0t58.bin"
public noncomputable def v01t58 : Nat → Nat := quadRow% "p0s1t58.bin"
public noncomputable def v00t59 : Nat → Nat := quadRow% "p0s0t59.bin"
public noncomputable def v01t59 : Nat → Nat := quadRow% "p0s1t59.bin"
public noncomputable def v00t60 : Nat → Nat := quadRow% "p0s0t60.bin"
public noncomputable def v01t60 : Nat → Nat := quadRow% "p0s1t60.bin"

namespace Raw

private theorem h49f0r0 : sweep 48 (prev false 48 (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) false) (prev false 48 (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) true) v00t49 (peak false) 0 243 = true := by
  decide +kernel


private theorem h49f1r0 : sweep 48 (prev false 48 (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) true) (prev false 48 (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) false) v01t49 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t49 : Good false 48 (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) (v00t49, v01t49) :=
  ⟨(piece h49f0r0),
   (piece h49f1r0)⟩

#print axioms c0t49


private theorem h50f0r0 : sweep 49 (prev false 49 (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) false) (prev false 49 (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) true) v00t50 (peak false) 0 243 = true := by
  decide +kernel


private theorem h50f1r0 : sweep 49 (prev false 49 (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) true) (prev false 49 (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) false) v01t50 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t50 : Good false 49 (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) (v00t50, v01t50) :=
  ⟨(piece h50f0r0),
   (piece h50f1r0)⟩

#print axioms c0t50


private theorem h51f0r0 : sweep 50 (prev false 50 (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) false) (prev false 50 (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) true) v00t51 (peak false) 0 243 = true := by
  decide +kernel


private theorem h51f1r0 : sweep 50 (prev false 50 (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) true) (prev false 50 (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) false) v01t51 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t51 : Good false 50 (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) (v00t51, v01t51) :=
  ⟨(piece h51f0r0),
   (piece h51f1r0)⟩

#print axioms c0t51


private theorem h52f0r0 : sweep 51 (prev false 51 (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) false) (prev false 51 (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) true) v00t52 (peak false) 0 243 = true := by
  decide +kernel


private theorem h52f1r0 : sweep 51 (prev false 51 (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) true) (prev false 51 (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) false) v01t52 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t52 : Good false 51 (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) (v00t52, v01t52) :=
  ⟨(piece h52f0r0),
   (piece h52f1r0)⟩

#print axioms c0t52


private theorem h53f0r0 : sweep 52 (prev false 52 (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) false) (prev false 52 (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) true) v00t53 (peak false) 0 243 = true := by
  decide +kernel


private theorem h53f1r0 : sweep 52 (prev false 52 (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) true) (prev false 52 (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) false) v01t53 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t53 : Good false 52 (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) (v00t53, v01t53) :=
  ⟨(piece h53f0r0),
   (piece h53f1r0)⟩

#print axioms c0t53


private theorem h54f0r0 : sweep 53 (prev false 53 (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) false) (prev false 53 (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) true) v00t54 (peak false) 0 243 = true := by
  decide +kernel


private theorem h54f1r0 : sweep 53 (prev false 53 (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) true) (prev false 53 (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) false) v01t54 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t54 : Good false 53 (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) (v00t54, v01t54) :=
  ⟨(piece h54f0r0),
   (piece h54f1r0)⟩

#print axioms c0t54


private theorem h55f0r0 : sweep 54 (prev false 54 (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) false) (prev false 54 (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) true) v00t55 (peak false) 0 243 = true := by
  decide +kernel


private theorem h55f1r0 : sweep 54 (prev false 54 (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) true) (prev false 54 (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) false) v01t55 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t55 : Good false 54 (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) (v00t55, v01t55) :=
  ⟨(piece h55f0r0),
   (piece h55f1r0)⟩

#print axioms c0t55


private theorem h56f0r0 : sweep 55 (prev false 55 (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) false) (prev false 55 (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) true) v00t56 (peak false) 0 243 = true := by
  decide +kernel


private theorem h56f1r0 : sweep 55 (prev false 55 (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) true) (prev false 55 (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) false) v01t56 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t56 : Good false 55 (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) (v00t56, v01t56) :=
  ⟨(piece h56f0r0),
   (piece h56f1r0)⟩

#print axioms c0t56


private theorem h57f0r0 : sweep 56 (prev false 56 (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) false) (prev false 56 (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) true) v00t57 (peak false) 0 243 = true := by
  decide +kernel


private theorem h57f1r0 : sweep 56 (prev false 56 (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) true) (prev false 56 (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) false) v01t57 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t57 : Good false 56 (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) (v00t57, v01t57) :=
  ⟨(piece h57f0r0),
   (piece h57f1r0)⟩

#print axioms c0t57


private theorem h58f0r0 : sweep 57 (prev false 57 (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) false) (prev false 57 (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) true) v00t58 (peak false) 0 243 = true := by
  decide +kernel


private theorem h58f1r0 : sweep 57 (prev false 57 (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) true) (prev false 57 (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) false) v01t58 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t58 : Good false 57 (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) (v00t58, v01t58) :=
  ⟨(piece h58f0r0),
   (piece h58f1r0)⟩

#print axioms c0t58


private theorem h59f0r0 : sweep 58 (prev false 58 (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) false) (prev false 58 (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) true) v00t59 (peak false) 0 243 = true := by
  decide +kernel


private theorem h59f1r0 : sweep 58 (prev false 58 (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) true) (prev false 58 (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) false) v01t59 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t59 : Good false 58 (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) (v00t59, v01t59) :=
  ⟨(piece h59f0r0),
   (piece h59f1r0)⟩

#print axioms c0t59


private theorem h60f0r0 : sweep 59 (prev false 59 (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) false) (prev false 59 (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) true) v00t60 (peak false) 0 243 = true := by
  decide +kernel


private theorem h60f1r0 : sweep 59 (prev false 59 (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) true) (prev false 59 (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) false) v01t60 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t60 : Good false 59 (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) (v00t60, v01t60) :=
  ⟨(piece h60f0r0),
   (piece h60f1r0)⟩

#print axioms c0t60

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
