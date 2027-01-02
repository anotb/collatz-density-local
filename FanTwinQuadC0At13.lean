module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead
public import FanTwinQuadD0At01
import all FanTwinQuadD0At01

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v00t13 : Nat → Nat := quadRow% "p0s0t13.bin"
public noncomputable def v01t13 : Nat → Nat := quadRow% "p0s1t13.bin"
public noncomputable def v00t14 : Nat → Nat := quadRow% "p0s0t14.bin"
public noncomputable def v01t14 : Nat → Nat := quadRow% "p0s1t14.bin"
public noncomputable def v00t15 : Nat → Nat := quadRow% "p0s0t15.bin"
public noncomputable def v01t15 : Nat → Nat := quadRow% "p0s1t15.bin"
public noncomputable def v00t16 : Nat → Nat := quadRow% "p0s0t16.bin"
public noncomputable def v01t16 : Nat → Nat := quadRow% "p0s1t16.bin"
public noncomputable def v00t17 : Nat → Nat := quadRow% "p0s0t17.bin"
public noncomputable def v01t17 : Nat → Nat := quadRow% "p0s1t17.bin"
public noncomputable def v00t18 : Nat → Nat := quadRow% "p0s0t18.bin"
public noncomputable def v01t18 : Nat → Nat := quadRow% "p0s1t18.bin"
public noncomputable def v00t19 : Nat → Nat := quadRow% "p0s0t19.bin"
public noncomputable def v01t19 : Nat → Nat := quadRow% "p0s1t19.bin"
public noncomputable def v00t20 : Nat → Nat := quadRow% "p0s0t20.bin"
public noncomputable def v01t20 : Nat → Nat := quadRow% "p0s1t20.bin"
public noncomputable def v00t21 : Nat → Nat := quadRow% "p0s0t21.bin"
public noncomputable def v01t21 : Nat → Nat := quadRow% "p0s1t21.bin"
public noncomputable def v00t22 : Nat → Nat := quadRow% "p0s0t22.bin"
public noncomputable def v01t22 : Nat → Nat := quadRow% "p0s1t22.bin"
public noncomputable def v00t23 : Nat → Nat := quadRow% "p0s0t23.bin"
public noncomputable def v01t23 : Nat → Nat := quadRow% "p0s1t23.bin"
public noncomputable def v00t24 : Nat → Nat := quadRow% "p0s0t24.bin"
public noncomputable def v01t24 : Nat → Nat := quadRow% "p0s1t24.bin"

namespace Raw

private theorem h13f0r0 : sweep 12 (prev false 12 (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) false) (prev false 12 (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) true) v00t13 (peak false) 0 243 = true := by
  decide +kernel


private theorem h13f1r0 : sweep 12 (prev false 12 (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) true) (prev false 12 (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) false) v01t13 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t13 : Good false 12 (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) (v00t13, v01t13) :=
  ⟨(piece h13f0r0),
   (piece h13f1r0)⟩

#print axioms c0t13


private theorem h14f0r0 : sweep 13 (prev false 13 (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) false) (prev false 13 (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) true) v00t14 (peak false) 0 243 = true := by
  decide +kernel


private theorem h14f1r0 : sweep 13 (prev false 13 (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) true) (prev false 13 (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) false) v01t14 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t14 : Good false 13 (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) (v00t14, v01t14) :=
  ⟨(piece h14f0r0),
   (piece h14f1r0)⟩

#print axioms c0t14


private theorem h15f0r0 : sweep 14 (prev false 14 (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) false) (prev false 14 (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) true) v00t15 (peak false) 0 243 = true := by
  decide +kernel


private theorem h15f1r0 : sweep 14 (prev false 14 (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) true) (prev false 14 (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) false) v01t15 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t15 : Good false 14 (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) (v00t15, v01t15) :=
  ⟨(piece h15f0r0),
   (piece h15f1r0)⟩

#print axioms c0t15


private theorem h16f0r0 : sweep 15 (prev false 15 (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) false) (prev false 15 (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) true) v00t16 (peak false) 0 243 = true := by
  decide +kernel


private theorem h16f1r0 : sweep 15 (prev false 15 (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) true) (prev false 15 (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) false) v01t16 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t16 : Good false 15 (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) (v00t16, v01t16) :=
  ⟨(piece h16f0r0),
   (piece h16f1r0)⟩

#print axioms c0t16


private theorem h17f0r0 : sweep 16 (prev false 16 (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) false) (prev false 16 (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) true) v00t17 (peak false) 0 243 = true := by
  decide +kernel


private theorem h17f1r0 : sweep 16 (prev false 16 (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) true) (prev false 16 (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) false) v01t17 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t17 : Good false 16 (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) (v00t17, v01t17) :=
  ⟨(piece h17f0r0),
   (piece h17f1r0)⟩

#print axioms c0t17


private theorem h18f0r0 : sweep 17 (prev false 17 (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) false) (prev false 17 (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) true) v00t18 (peak false) 0 243 = true := by
  decide +kernel


private theorem h18f1r0 : sweep 17 (prev false 17 (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) true) (prev false 17 (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) false) v01t18 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t18 : Good false 17 (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) (v00t18, v01t18) :=
  ⟨(piece h18f0r0),
   (piece h18f1r0)⟩

#print axioms c0t18


private theorem h19f0r0 : sweep 18 (prev false 18 (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) false) (prev false 18 (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) true) v00t19 (peak false) 0 243 = true := by
  decide +kernel


private theorem h19f1r0 : sweep 18 (prev false 18 (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) true) (prev false 18 (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) false) v01t19 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t19 : Good false 18 (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) (v00t19, v01t19) :=
  ⟨(piece h19f0r0),
   (piece h19f1r0)⟩

#print axioms c0t19


private theorem h20f0r0 : sweep 19 (prev false 19 (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) false) (prev false 19 (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) true) v00t20 (peak false) 0 243 = true := by
  decide +kernel


private theorem h20f1r0 : sweep 19 (prev false 19 (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) true) (prev false 19 (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) false) v01t20 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t20 : Good false 19 (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) (v00t20, v01t20) :=
  ⟨(piece h20f0r0),
   (piece h20f1r0)⟩

#print axioms c0t20


private theorem h21f0r0 : sweep 20 (prev false 20 (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) false) (prev false 20 (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) true) v00t21 (peak false) 0 243 = true := by
  decide +kernel


private theorem h21f1r0 : sweep 20 (prev false 20 (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) true) (prev false 20 (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) false) v01t21 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t21 : Good false 20 (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) (v00t21, v01t21) :=
  ⟨(piece h21f0r0),
   (piece h21f1r0)⟩

#print axioms c0t21


private theorem h22f0r0 : sweep 21 (prev false 21 (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) false) (prev false 21 (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) true) v00t22 (peak false) 0 243 = true := by
  decide +kernel


private theorem h22f1r0 : sweep 21 (prev false 21 (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) true) (prev false 21 (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) false) v01t22 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t22 : Good false 21 (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) (v00t22, v01t22) :=
  ⟨(piece h22f0r0),
   (piece h22f1r0)⟩

#print axioms c0t22


private theorem h23f0r0 : sweep 22 (prev false 22 (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) false) (prev false 22 (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) true) v00t23 (peak false) 0 243 = true := by
  decide +kernel


private theorem h23f1r0 : sweep 22 (prev false 22 (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) true) (prev false 22 (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) false) v01t23 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t23 : Good false 22 (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) (v00t23, v01t23) :=
  ⟨(piece h23f0r0),
   (piece h23f1r0)⟩

#print axioms c0t23


private theorem h24f0r0 : sweep 23 (prev false 23 (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) false) (prev false 23 (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) true) v00t24 (peak false) 0 243 = true := by
  decide +kernel


private theorem h24f1r0 : sweep 23 (prev false 23 (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) true) (prev false 23 (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) false) v01t24 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t24 : Good false 23 (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) (v00t24, v01t24) :=
  ⟨(piece h24f0r0),
   (piece h24f1r0)⟩

#print axioms c0t24

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
