module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead
public import FanTwinQuadC1At13
import all FanTwinQuadC1At13

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v10t25 : Nat → Nat := quadRow% "p1s0t25.bin"
public noncomputable def v11t25 : Nat → Nat := quadRow% "p1s1t25.bin"
public noncomputable def v10t26 : Nat → Nat := quadRow% "p1s0t26.bin"
public noncomputable def v11t26 : Nat → Nat := quadRow% "p1s1t26.bin"
public noncomputable def v10t27 : Nat → Nat := quadRow% "p1s0t27.bin"
public noncomputable def v11t27 : Nat → Nat := quadRow% "p1s1t27.bin"
public noncomputable def v10t28 : Nat → Nat := quadRow% "p1s0t28.bin"
public noncomputable def v11t28 : Nat → Nat := quadRow% "p1s1t28.bin"
public noncomputable def v10t29 : Nat → Nat := quadRow% "p1s0t29.bin"
public noncomputable def v11t29 : Nat → Nat := quadRow% "p1s1t29.bin"
public noncomputable def v10t30 : Nat → Nat := quadRow% "p1s0t30.bin"
public noncomputable def v11t30 : Nat → Nat := quadRow% "p1s1t30.bin"
public noncomputable def v10t31 : Nat → Nat := quadRow% "p1s0t31.bin"
public noncomputable def v11t31 : Nat → Nat := quadRow% "p1s1t31.bin"
public noncomputable def v10t32 : Nat → Nat := quadRow% "p1s0t32.bin"
public noncomputable def v11t32 : Nat → Nat := quadRow% "p1s1t32.bin"
public noncomputable def v10t33 : Nat → Nat := quadRow% "p1s0t33.bin"
public noncomputable def v11t33 : Nat → Nat := quadRow% "p1s1t33.bin"
public noncomputable def v10t34 : Nat → Nat := quadRow% "p1s0t34.bin"
public noncomputable def v11t34 : Nat → Nat := quadRow% "p1s1t34.bin"
public noncomputable def v10t35 : Nat → Nat := quadRow% "p1s0t35.bin"
public noncomputable def v11t35 : Nat → Nat := quadRow% "p1s1t35.bin"
public noncomputable def v10t36 : Nat → Nat := quadRow% "p1s0t36.bin"
public noncomputable def v11t36 : Nat → Nat := quadRow% "p1s1t36.bin"

namespace Raw

private theorem h25f0r0 : sweep 24 (prev true 24 (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) false) (prev true 24 (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) true) v10t25 (peak true) 0 243 = true := by
  decide +kernel


private theorem h25f1r0 : sweep 24 (prev true 24 (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) true) (prev true 24 (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) false) v11t25 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t25 : Good true 24 (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) (v10t25, v11t25) :=
  ⟨(piece h25f0r0),
   (piece h25f1r0)⟩

#print axioms c1t25


private theorem h26f0r0 : sweep 25 (prev true 25 (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) false) (prev true 25 (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) true) v10t26 (peak true) 0 243 = true := by
  decide +kernel


private theorem h26f1r0 : sweep 25 (prev true 25 (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) true) (prev true 25 (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) false) v11t26 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t26 : Good true 25 (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) (v10t26, v11t26) :=
  ⟨(piece h26f0r0),
   (piece h26f1r0)⟩

#print axioms c1t26


private theorem h27f0r0 : sweep 26 (prev true 26 (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) false) (prev true 26 (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) true) v10t27 (peak true) 0 243 = true := by
  decide +kernel


private theorem h27f1r0 : sweep 26 (prev true 26 (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) true) (prev true 26 (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) false) v11t27 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t27 : Good true 26 (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) (v10t27, v11t27) :=
  ⟨(piece h27f0r0),
   (piece h27f1r0)⟩

#print axioms c1t27


private theorem h28f0r0 : sweep 27 (prev true 27 (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) false) (prev true 27 (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) true) v10t28 (peak true) 0 243 = true := by
  decide +kernel


private theorem h28f1r0 : sweep 27 (prev true 27 (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) true) (prev true 27 (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) false) v11t28 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t28 : Good true 27 (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) (v10t28, v11t28) :=
  ⟨(piece h28f0r0),
   (piece h28f1r0)⟩

#print axioms c1t28


private theorem h29f0r0 : sweep 28 (prev true 28 (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) false) (prev true 28 (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) true) v10t29 (peak true) 0 243 = true := by
  decide +kernel


private theorem h29f1r0 : sweep 28 (prev true 28 (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) true) (prev true 28 (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) false) v11t29 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t29 : Good true 28 (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) (v10t29, v11t29) :=
  ⟨(piece h29f0r0),
   (piece h29f1r0)⟩

#print axioms c1t29


private theorem h30f0r0 : sweep 29 (prev true 29 (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) false) (prev true 29 (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) true) v10t30 (peak true) 0 243 = true := by
  decide +kernel


private theorem h30f1r0 : sweep 29 (prev true 29 (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) true) (prev true 29 (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) false) v11t30 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t30 : Good true 29 (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) (v10t30, v11t30) :=
  ⟨(piece h30f0r0),
   (piece h30f1r0)⟩

#print axioms c1t30


private theorem h31f0r0 : sweep 30 (prev true 30 (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) false) (prev true 30 (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) true) v10t31 (peak true) 0 243 = true := by
  decide +kernel


private theorem h31f1r0 : sweep 30 (prev true 30 (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) true) (prev true 30 (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) false) v11t31 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t31 : Good true 30 (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) (v10t31, v11t31) :=
  ⟨(piece h31f0r0),
   (piece h31f1r0)⟩

#print axioms c1t31


private theorem h32f0r0 : sweep 31 (prev true 31 (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) false) (prev true 31 (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) true) v10t32 (peak true) 0 243 = true := by
  decide +kernel


private theorem h32f1r0 : sweep 31 (prev true 31 (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) true) (prev true 31 (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) false) v11t32 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t32 : Good true 31 (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) (v10t32, v11t32) :=
  ⟨(piece h32f0r0),
   (piece h32f1r0)⟩

#print axioms c1t32


private theorem h33f0r0 : sweep 32 (prev true 32 (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) false) (prev true 32 (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) true) v10t33 (peak true) 0 243 = true := by
  decide +kernel


private theorem h33f1r0 : sweep 32 (prev true 32 (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) true) (prev true 32 (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) false) v11t33 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t33 : Good true 32 (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) (v10t33, v11t33) :=
  ⟨(piece h33f0r0),
   (piece h33f1r0)⟩

#print axioms c1t33


private theorem h34f0r0 : sweep 33 (prev true 33 (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) false) (prev true 33 (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) true) v10t34 (peak true) 0 243 = true := by
  decide +kernel


private theorem h34f1r0 : sweep 33 (prev true 33 (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) true) (prev true 33 (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) false) v11t34 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t34 : Good true 33 (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) (v10t34, v11t34) :=
  ⟨(piece h34f0r0),
   (piece h34f1r0)⟩

#print axioms c1t34


private theorem h35f0r0 : sweep 34 (prev true 34 (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) false) (prev true 34 (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) true) v10t35 (peak true) 0 243 = true := by
  decide +kernel


private theorem h35f1r0 : sweep 34 (prev true 34 (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) true) (prev true 34 (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) false) v11t35 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t35 : Good true 34 (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) (v10t35, v11t35) :=
  ⟨(piece h35f0r0),
   (piece h35f1r0)⟩

#print axioms c1t35


private theorem h36f0r0 : sweep 35 (prev true 35 (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) false) (prev true 35 (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) true) v10t36 (peak true) 0 243 = true := by
  decide +kernel


private theorem h36f1r0 : sweep 35 (prev true 35 (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) true) (prev true 35 (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) false) v11t36 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t36 : Good true 35 (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) (v10t36, v11t36) :=
  ⟨(piece h36f0r0),
   (piece h36f1r0)⟩

#print axioms c1t36

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
