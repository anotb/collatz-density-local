module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead
public import FanTwinQuadC1At01
import all FanTwinQuadC1At01

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v10t13 : Nat → Nat := quadRow% "p1s0t13.bin"
public noncomputable def v11t13 : Nat → Nat := quadRow% "p1s1t13.bin"
public noncomputable def v10t14 : Nat → Nat := quadRow% "p1s0t14.bin"
public noncomputable def v11t14 : Nat → Nat := quadRow% "p1s1t14.bin"
public noncomputable def v10t15 : Nat → Nat := quadRow% "p1s0t15.bin"
public noncomputable def v11t15 : Nat → Nat := quadRow% "p1s1t15.bin"
public noncomputable def v10t16 : Nat → Nat := quadRow% "p1s0t16.bin"
public noncomputable def v11t16 : Nat → Nat := quadRow% "p1s1t16.bin"
public noncomputable def v10t17 : Nat → Nat := quadRow% "p1s0t17.bin"
public noncomputable def v11t17 : Nat → Nat := quadRow% "p1s1t17.bin"
public noncomputable def v10t18 : Nat → Nat := quadRow% "p1s0t18.bin"
public noncomputable def v11t18 : Nat → Nat := quadRow% "p1s1t18.bin"
public noncomputable def v10t19 : Nat → Nat := quadRow% "p1s0t19.bin"
public noncomputable def v11t19 : Nat → Nat := quadRow% "p1s1t19.bin"
public noncomputable def v10t20 : Nat → Nat := quadRow% "p1s0t20.bin"
public noncomputable def v11t20 : Nat → Nat := quadRow% "p1s1t20.bin"
public noncomputable def v10t21 : Nat → Nat := quadRow% "p1s0t21.bin"
public noncomputable def v11t21 : Nat → Nat := quadRow% "p1s1t21.bin"
public noncomputable def v10t22 : Nat → Nat := quadRow% "p1s0t22.bin"
public noncomputable def v11t22 : Nat → Nat := quadRow% "p1s1t22.bin"
public noncomputable def v10t23 : Nat → Nat := quadRow% "p1s0t23.bin"
public noncomputable def v11t23 : Nat → Nat := quadRow% "p1s1t23.bin"
public noncomputable def v10t24 : Nat → Nat := quadRow% "p1s0t24.bin"
public noncomputable def v11t24 : Nat → Nat := quadRow% "p1s1t24.bin"

namespace Raw

private theorem h13f0r0 : sweep 12 (prev true 12 (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) false) (prev true 12 (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) true) v10t13 (peak true) 0 243 = true := by
  decide +kernel


private theorem h13f1r0 : sweep 12 (prev true 12 (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) true) (prev true 12 (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) false) v11t13 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t13 : Good true 12 (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) (v10t13, v11t13) :=
  ⟨(piece h13f0r0),
   (piece h13f1r0)⟩

#print axioms c1t13


private theorem h14f0r0 : sweep 13 (prev true 13 (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) false) (prev true 13 (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) true) v10t14 (peak true) 0 243 = true := by
  decide +kernel


private theorem h14f1r0 : sweep 13 (prev true 13 (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) true) (prev true 13 (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) false) v11t14 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t14 : Good true 13 (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) (v10t14, v11t14) :=
  ⟨(piece h14f0r0),
   (piece h14f1r0)⟩

#print axioms c1t14


private theorem h15f0r0 : sweep 14 (prev true 14 (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) false) (prev true 14 (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) true) v10t15 (peak true) 0 243 = true := by
  decide +kernel


private theorem h15f1r0 : sweep 14 (prev true 14 (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) true) (prev true 14 (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) false) v11t15 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t15 : Good true 14 (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) (v10t15, v11t15) :=
  ⟨(piece h15f0r0),
   (piece h15f1r0)⟩

#print axioms c1t15


private theorem h16f0r0 : sweep 15 (prev true 15 (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) false) (prev true 15 (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) true) v10t16 (peak true) 0 243 = true := by
  decide +kernel


private theorem h16f1r0 : sweep 15 (prev true 15 (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) true) (prev true 15 (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) false) v11t16 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t16 : Good true 15 (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) (v10t16, v11t16) :=
  ⟨(piece h16f0r0),
   (piece h16f1r0)⟩

#print axioms c1t16


private theorem h17f0r0 : sweep 16 (prev true 16 (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) false) (prev true 16 (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) true) v10t17 (peak true) 0 243 = true := by
  decide +kernel


private theorem h17f1r0 : sweep 16 (prev true 16 (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) true) (prev true 16 (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) false) v11t17 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t17 : Good true 16 (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) (v10t17, v11t17) :=
  ⟨(piece h17f0r0),
   (piece h17f1r0)⟩

#print axioms c1t17


private theorem h18f0r0 : sweep 17 (prev true 17 (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) false) (prev true 17 (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) true) v10t18 (peak true) 0 243 = true := by
  decide +kernel


private theorem h18f1r0 : sweep 17 (prev true 17 (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) true) (prev true 17 (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) false) v11t18 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t18 : Good true 17 (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) (v10t18, v11t18) :=
  ⟨(piece h18f0r0),
   (piece h18f1r0)⟩

#print axioms c1t18


private theorem h19f0r0 : sweep 18 (prev true 18 (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) false) (prev true 18 (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) true) v10t19 (peak true) 0 243 = true := by
  decide +kernel


private theorem h19f1r0 : sweep 18 (prev true 18 (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) true) (prev true 18 (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) false) v11t19 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t19 : Good true 18 (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) (v10t19, v11t19) :=
  ⟨(piece h19f0r0),
   (piece h19f1r0)⟩

#print axioms c1t19


private theorem h20f0r0 : sweep 19 (prev true 19 (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) false) (prev true 19 (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) true) v10t20 (peak true) 0 243 = true := by
  decide +kernel


private theorem h20f1r0 : sweep 19 (prev true 19 (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) true) (prev true 19 (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) false) v11t20 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t20 : Good true 19 (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) (v10t20, v11t20) :=
  ⟨(piece h20f0r0),
   (piece h20f1r0)⟩

#print axioms c1t20


private theorem h21f0r0 : sweep 20 (prev true 20 (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) false) (prev true 20 (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) true) v10t21 (peak true) 0 243 = true := by
  decide +kernel


private theorem h21f1r0 : sweep 20 (prev true 20 (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) true) (prev true 20 (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) false) v11t21 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t21 : Good true 20 (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) (v10t21, v11t21) :=
  ⟨(piece h21f0r0),
   (piece h21f1r0)⟩

#print axioms c1t21


private theorem h22f0r0 : sweep 21 (prev true 21 (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) false) (prev true 21 (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) true) v10t22 (peak true) 0 243 = true := by
  decide +kernel


private theorem h22f1r0 : sweep 21 (prev true 21 (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) true) (prev true 21 (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) false) v11t22 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t22 : Good true 21 (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) (v10t22, v11t22) :=
  ⟨(piece h22f0r0),
   (piece h22f1r0)⟩

#print axioms c1t22


private theorem h23f0r0 : sweep 22 (prev true 22 (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) false) (prev true 22 (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) true) v10t23 (peak true) 0 243 = true := by
  decide +kernel


private theorem h23f1r0 : sweep 22 (prev true 22 (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) true) (prev true 22 (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) false) v11t23 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t23 : Good true 22 (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) (v10t23, v11t23) :=
  ⟨(piece h23f0r0),
   (piece h23f1r0)⟩

#print axioms c1t23


private theorem h24f0r0 : sweep 23 (prev true 23 (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) false) (prev true 23 (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) true) v10t24 (peak true) 0 243 = true := by
  decide +kernel


private theorem h24f1r0 : sweep 23 (prev true 23 (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) true) (prev true 23 (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) false) v11t24 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t24 : Good true 23 (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) (v10t24, v11t24) :=
  ⟨(piece h24f0r0),
   (piece h24f1r0)⟩

#print axioms c1t24

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
