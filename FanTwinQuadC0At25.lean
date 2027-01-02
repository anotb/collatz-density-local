module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead
public import FanTwinQuadC0At13
import all FanTwinQuadC0At13

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v00t25 : Nat → Nat := quadRow% "p0s0t25.bin"
public noncomputable def v01t25 : Nat → Nat := quadRow% "p0s1t25.bin"
public noncomputable def v00t26 : Nat → Nat := quadRow% "p0s0t26.bin"
public noncomputable def v01t26 : Nat → Nat := quadRow% "p0s1t26.bin"
public noncomputable def v00t27 : Nat → Nat := quadRow% "p0s0t27.bin"
public noncomputable def v01t27 : Nat → Nat := quadRow% "p0s1t27.bin"
public noncomputable def v00t28 : Nat → Nat := quadRow% "p0s0t28.bin"
public noncomputable def v01t28 : Nat → Nat := quadRow% "p0s1t28.bin"
public noncomputable def v00t29 : Nat → Nat := quadRow% "p0s0t29.bin"
public noncomputable def v01t29 : Nat → Nat := quadRow% "p0s1t29.bin"
public noncomputable def v00t30 : Nat → Nat := quadRow% "p0s0t30.bin"
public noncomputable def v01t30 : Nat → Nat := quadRow% "p0s1t30.bin"
public noncomputable def v00t31 : Nat → Nat := quadRow% "p0s0t31.bin"
public noncomputable def v01t31 : Nat → Nat := quadRow% "p0s1t31.bin"
public noncomputable def v00t32 : Nat → Nat := quadRow% "p0s0t32.bin"
public noncomputable def v01t32 : Nat → Nat := quadRow% "p0s1t32.bin"
public noncomputable def v00t33 : Nat → Nat := quadRow% "p0s0t33.bin"
public noncomputable def v01t33 : Nat → Nat := quadRow% "p0s1t33.bin"
public noncomputable def v00t34 : Nat → Nat := quadRow% "p0s0t34.bin"
public noncomputable def v01t34 : Nat → Nat := quadRow% "p0s1t34.bin"
public noncomputable def v00t35 : Nat → Nat := quadRow% "p0s0t35.bin"
public noncomputable def v01t35 : Nat → Nat := quadRow% "p0s1t35.bin"
public noncomputable def v00t36 : Nat → Nat := quadRow% "p0s0t36.bin"
public noncomputable def v01t36 : Nat → Nat := quadRow% "p0s1t36.bin"

namespace Raw

private theorem h25f0r0 : sweep 24 (prev false 24 (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) false) (prev false 24 (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) true) v00t25 (peak false) 0 243 = true := by
  decide +kernel


private theorem h25f1r0 : sweep 24 (prev false 24 (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) true) (prev false 24 (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) false) v01t25 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t25 : Good false 24 (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) (v00t25, v01t25) :=
  ⟨(piece h25f0r0),
   (piece h25f1r0)⟩

#print axioms c0t25


private theorem h26f0r0 : sweep 25 (prev false 25 (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) false) (prev false 25 (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) true) v00t26 (peak false) 0 243 = true := by
  decide +kernel


private theorem h26f1r0 : sweep 25 (prev false 25 (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) true) (prev false 25 (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) false) v01t26 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t26 : Good false 25 (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) (v00t26, v01t26) :=
  ⟨(piece h26f0r0),
   (piece h26f1r0)⟩

#print axioms c0t26


private theorem h27f0r0 : sweep 26 (prev false 26 (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) false) (prev false 26 (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) true) v00t27 (peak false) 0 243 = true := by
  decide +kernel


private theorem h27f1r0 : sweep 26 (prev false 26 (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) true) (prev false 26 (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) false) v01t27 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t27 : Good false 26 (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) (v00t27, v01t27) :=
  ⟨(piece h27f0r0),
   (piece h27f1r0)⟩

#print axioms c0t27


private theorem h28f0r0 : sweep 27 (prev false 27 (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) false) (prev false 27 (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) true) v00t28 (peak false) 0 243 = true := by
  decide +kernel


private theorem h28f1r0 : sweep 27 (prev false 27 (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) true) (prev false 27 (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) false) v01t28 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t28 : Good false 27 (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) (v00t28, v01t28) :=
  ⟨(piece h28f0r0),
   (piece h28f1r0)⟩

#print axioms c0t28


private theorem h29f0r0 : sweep 28 (prev false 28 (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) false) (prev false 28 (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) true) v00t29 (peak false) 0 243 = true := by
  decide +kernel


private theorem h29f1r0 : sweep 28 (prev false 28 (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) true) (prev false 28 (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) false) v01t29 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t29 : Good false 28 (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) (v00t29, v01t29) :=
  ⟨(piece h29f0r0),
   (piece h29f1r0)⟩

#print axioms c0t29


private theorem h30f0r0 : sweep 29 (prev false 29 (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) false) (prev false 29 (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) true) v00t30 (peak false) 0 243 = true := by
  decide +kernel


private theorem h30f1r0 : sweep 29 (prev false 29 (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) true) (prev false 29 (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) false) v01t30 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t30 : Good false 29 (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) (v00t30, v01t30) :=
  ⟨(piece h30f0r0),
   (piece h30f1r0)⟩

#print axioms c0t30


private theorem h31f0r0 : sweep 30 (prev false 30 (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) false) (prev false 30 (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) true) v00t31 (peak false) 0 243 = true := by
  decide +kernel


private theorem h31f1r0 : sweep 30 (prev false 30 (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) true) (prev false 30 (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) false) v01t31 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t31 : Good false 30 (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) (v00t31, v01t31) :=
  ⟨(piece h31f0r0),
   (piece h31f1r0)⟩

#print axioms c0t31


private theorem h32f0r0 : sweep 31 (prev false 31 (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) false) (prev false 31 (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) true) v00t32 (peak false) 0 243 = true := by
  decide +kernel


private theorem h32f1r0 : sweep 31 (prev false 31 (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) true) (prev false 31 (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) false) v01t32 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t32 : Good false 31 (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) (v00t32, v01t32) :=
  ⟨(piece h32f0r0),
   (piece h32f1r0)⟩

#print axioms c0t32


private theorem h33f0r0 : sweep 32 (prev false 32 (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) false) (prev false 32 (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) true) v00t33 (peak false) 0 243 = true := by
  decide +kernel


private theorem h33f1r0 : sweep 32 (prev false 32 (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) true) (prev false 32 (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) false) v01t33 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t33 : Good false 32 (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) (v00t33, v01t33) :=
  ⟨(piece h33f0r0),
   (piece h33f1r0)⟩

#print axioms c0t33


private theorem h34f0r0 : sweep 33 (prev false 33 (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) false) (prev false 33 (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) true) v00t34 (peak false) 0 243 = true := by
  decide +kernel


private theorem h34f1r0 : sweep 33 (prev false 33 (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) true) (prev false 33 (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) false) v01t34 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t34 : Good false 33 (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) (v00t34, v01t34) :=
  ⟨(piece h34f0r0),
   (piece h34f1r0)⟩

#print axioms c0t34


private theorem h35f0r0 : sweep 34 (prev false 34 (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) false) (prev false 34 (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) true) v00t35 (peak false) 0 243 = true := by
  decide +kernel


private theorem h35f1r0 : sweep 34 (prev false 34 (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) true) (prev false 34 (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) false) v01t35 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t35 : Good false 34 (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) (v00t35, v01t35) :=
  ⟨(piece h35f0r0),
   (piece h35f1r0)⟩

#print axioms c0t35


private theorem h36f0r0 : sweep 35 (prev false 35 (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) false) (prev false 35 (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) true) v00t36 (peak false) 0 243 = true := by
  decide +kernel


private theorem h36f1r0 : sweep 35 (prev false 35 (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) true) (prev false 35 (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) false) v01t36 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t36 : Good false 35 (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) (v00t36, v01t36) :=
  ⟨(piece h36f0r0),
   (piece h36f1r0)⟩

#print axioms c0t36

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
