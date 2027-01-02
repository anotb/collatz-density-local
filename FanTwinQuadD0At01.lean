module
public meta import FanTwinQuadRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

public noncomputable def v00t01 : Nat → Nat := quadRow% "p0s0t01.bin"

public noncomputable def v01t01 : Nat → Nat := quadRow% "p0s1t01.bin"

public noncomputable def v00t02 : Nat → Nat := quadRow% "p0s0t02.bin"

public noncomputable def v01t02 : Nat → Nat := quadRow% "p0s1t02.bin"

public noncomputable def v00t03 : Nat → Nat := quadRow% "p0s0t03.bin"

public noncomputable def v01t03 : Nat → Nat := quadRow% "p0s1t03.bin"

public noncomputable def v00t04 : Nat → Nat := quadRow% "p0s0t04.bin"

public noncomputable def v01t04 : Nat → Nat := quadRow% "p0s1t04.bin"

public noncomputable def v00t05 : Nat → Nat := quadRow% "p0s0t05.bin"

public noncomputable def v01t05 : Nat → Nat := quadRow% "p0s1t05.bin"

public noncomputable def v00t06 : Nat → Nat := quadRow% "p0s0t06.bin"

public noncomputable def v01t06 : Nat → Nat := quadRow% "p0s1t06.bin"

public noncomputable def v00t07 : Nat → Nat := quadRow% "p0s0t07.bin"

public noncomputable def v01t07 : Nat → Nat := quadRow% "p0s1t07.bin"

public noncomputable def v00t08 : Nat → Nat := quadRow% "p0s0t08.bin"

public noncomputable def v01t08 : Nat → Nat := quadRow% "p0s1t08.bin"

public noncomputable def v00t09 : Nat → Nat := quadRow% "p0s0t09.bin"

public noncomputable def v01t09 : Nat → Nat := quadRow% "p0s1t09.bin"

public noncomputable def v00t10 : Nat → Nat := quadRow% "p0s0t10.bin"

public noncomputable def v01t10 : Nat → Nat := quadRow% "p0s1t10.bin"

public noncomputable def v00t11 : Nat → Nat := quadRow% "p0s0t11.bin"

public noncomputable def v01t11 : Nat → Nat := quadRow% "p0s1t11.bin"

public noncomputable def v00t12 : Nat → Nat := quadRow% "p0s0t12.bin"

public noncomputable def v01t12 : Nat → Nat := quadRow% "p0s1t12.bin"

private theorem first : v01t12 0 = v01t12 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
