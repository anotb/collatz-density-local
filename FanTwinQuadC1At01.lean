module
public import FanTwinQuadSeed
public meta import FanTwinQuadRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000
set_option Elab.async false

public noncomputable def v10t01 : Nat → Nat := quadRow% "p1s0t01.bin"
public noncomputable def v11t01 : Nat → Nat := quadRow% "p1s1t01.bin"
public noncomputable def v10t02 : Nat → Nat := quadRow% "p1s0t02.bin"
public noncomputable def v11t02 : Nat → Nat := quadRow% "p1s1t02.bin"
public noncomputable def v10t03 : Nat → Nat := quadRow% "p1s0t03.bin"
public noncomputable def v11t03 : Nat → Nat := quadRow% "p1s1t03.bin"
public noncomputable def v10t04 : Nat → Nat := quadRow% "p1s0t04.bin"
public noncomputable def v11t04 : Nat → Nat := quadRow% "p1s1t04.bin"
public noncomputable def v10t05 : Nat → Nat := quadRow% "p1s0t05.bin"
public noncomputable def v11t05 : Nat → Nat := quadRow% "p1s1t05.bin"
public noncomputable def v10t06 : Nat → Nat := quadRow% "p1s0t06.bin"
public noncomputable def v11t06 : Nat → Nat := quadRow% "p1s1t06.bin"
public noncomputable def v10t07 : Nat → Nat := quadRow% "p1s0t07.bin"
public noncomputable def v11t07 : Nat → Nat := quadRow% "p1s1t07.bin"
public noncomputable def v10t08 : Nat → Nat := quadRow% "p1s0t08.bin"
public noncomputable def v11t08 : Nat → Nat := quadRow% "p1s1t08.bin"
public noncomputable def v10t09 : Nat → Nat := quadRow% "p1s0t09.bin"
public noncomputable def v11t09 : Nat → Nat := quadRow% "p1s1t09.bin"
public noncomputable def v10t10 : Nat → Nat := quadRow% "p1s0t10.bin"
public noncomputable def v11t10 : Nat → Nat := quadRow% "p1s1t10.bin"
public noncomputable def v10t11 : Nat → Nat := quadRow% "p1s0t11.bin"
public noncomputable def v11t11 : Nat → Nat := quadRow% "p1s1t11.bin"
public noncomputable def v10t12 : Nat → Nat := quadRow% "p1s0t12.bin"
public noncomputable def v11t12 : Nat → Nat := quadRow% "p1s1t12.bin"

namespace Raw

private theorem h1f0r0 : sweep 0 (fastPrev true 0 base base base base false) (fastPrev true 0 base base base base true) v10t01 (peak true) 0 243 = true := by
  decide +kernel


private theorem h1f1r0 : sweep 0 (fastPrev true 0 base base base base true) (fastPrev true 0 base base base base false) v11t01 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t01 : Good true 0 base base base base (v10t01, v11t01) :=
  ⟨(fastPiece (s:=false) h1f0r0),
   (fastPiece (s:=true) h1f1r0)⟩

#print axioms c1t01


private theorem h2f0r0 : sweep 1 (fastPrev true 1 (v10t01, v11t01) base base base false) (fastPrev true 1 (v10t01, v11t01) base base base true) v10t02 (peak true) 0 243 = true := by
  decide +kernel


private theorem h2f1r0 : sweep 1 (fastPrev true 1 (v10t01, v11t01) base base base true) (fastPrev true 1 (v10t01, v11t01) base base base false) v11t02 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t02 : Good true 1 (v10t01, v11t01) base base base (v10t02, v11t02) :=
  ⟨(fastPiece (s:=false) h2f0r0),
   (fastPiece (s:=true) h2f1r0)⟩

#print axioms c1t02


private theorem h3f0r0 : sweep 2 (fastPrev true 2 (v10t02, v11t02) (v10t01, v11t01) base base false) (fastPrev true 2 (v10t02, v11t02) (v10t01, v11t01) base base true) v10t03 (peak true) 0 243 = true := by
  decide +kernel


private theorem h3f1r0 : sweep 2 (fastPrev true 2 (v10t02, v11t02) (v10t01, v11t01) base base true) (fastPrev true 2 (v10t02, v11t02) (v10t01, v11t01) base base false) v11t03 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t03 : Good true 2 (v10t02, v11t02) (v10t01, v11t01) base base (v10t03, v11t03) :=
  ⟨(fastPiece (s:=false) h3f0r0),
   (fastPiece (s:=true) h3f1r0)⟩

#print axioms c1t03


private theorem h4f0r0 : sweep 3 (fastPrev true 3 (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) base false) (fastPrev true 3 (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) base true) v10t04 (peak true) 0 243 = true := by
  decide +kernel


private theorem h4f1r0 : sweep 3 (fastPrev true 3 (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) base true) (fastPrev true 3 (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) base false) v11t04 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t04 : Good true 3 (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) base (v10t04, v11t04) :=
  ⟨(fastPiece (s:=false) h4f0r0),
   (fastPiece (s:=true) h4f1r0)⟩

#print axioms c1t04


private theorem h5f0r0 : sweep 4 (prev true 4 (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) false) (prev true 4 (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) true) v10t05 (peak true) 0 243 = true := by
  decide +kernel


private theorem h5f1r0 : sweep 4 (prev true 4 (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) true) (prev true 4 (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) false) v11t05 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t05 : Good true 4 (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) (v10t05, v11t05) :=
  ⟨(piece h5f0r0),
   (piece h5f1r0)⟩

#print axioms c1t05


private theorem h6f0r0 : sweep 5 (prev true 5 (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) false) (prev true 5 (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) true) v10t06 (peak true) 0 243 = true := by
  decide +kernel


private theorem h6f1r0 : sweep 5 (prev true 5 (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) true) (prev true 5 (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) false) v11t06 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t06 : Good true 5 (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) (v10t06, v11t06) :=
  ⟨(piece h6f0r0),
   (piece h6f1r0)⟩

#print axioms c1t06


private theorem h7f0r0 : sweep 6 (prev true 6 (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) false) (prev true 6 (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) true) v10t07 (peak true) 0 243 = true := by
  decide +kernel


private theorem h7f1r0 : sweep 6 (prev true 6 (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) true) (prev true 6 (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) false) v11t07 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t07 : Good true 6 (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) (v10t07, v11t07) :=
  ⟨(piece h7f0r0),
   (piece h7f1r0)⟩

#print axioms c1t07


private theorem h8f0r0 : sweep 7 (prev true 7 (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) false) (prev true 7 (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) true) v10t08 (peak true) 0 243 = true := by
  decide +kernel


private theorem h8f1r0 : sweep 7 (prev true 7 (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) true) (prev true 7 (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) false) v11t08 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t08 : Good true 7 (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) (v10t08, v11t08) :=
  ⟨(piece h8f0r0),
   (piece h8f1r0)⟩

#print axioms c1t08


private theorem h9f0r0 : sweep 8 (prev true 8 (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) false) (prev true 8 (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) true) v10t09 (peak true) 0 243 = true := by
  decide +kernel


private theorem h9f1r0 : sweep 8 (prev true 8 (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) true) (prev true 8 (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) false) v11t09 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t09 : Good true 8 (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) (v10t09, v11t09) :=
  ⟨(piece h9f0r0),
   (piece h9f1r0)⟩

#print axioms c1t09


private theorem h10f0r0 : sweep 9 (prev true 9 (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) false) (prev true 9 (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) true) v10t10 (peak true) 0 243 = true := by
  decide +kernel


private theorem h10f1r0 : sweep 9 (prev true 9 (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) true) (prev true 9 (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) false) v11t10 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t10 : Good true 9 (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) (v10t10, v11t10) :=
  ⟨(piece h10f0r0),
   (piece h10f1r0)⟩

#print axioms c1t10


private theorem h11f0r0 : sweep 10 (prev true 10 (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) false) (prev true 10 (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) true) v10t11 (peak true) 0 243 = true := by
  decide +kernel


private theorem h11f1r0 : sweep 10 (prev true 10 (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) true) (prev true 10 (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) false) v11t11 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t11 : Good true 10 (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) (v10t11, v11t11) :=
  ⟨(piece h11f0r0),
   (piece h11f1r0)⟩

#print axioms c1t11


private theorem h12f0r0 : sweep 11 (prev true 11 (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) false) (prev true 11 (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) true) v10t12 (peak true) 0 243 = true := by
  decide +kernel


private theorem h12f1r0 : sweep 11 (prev true 11 (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) true) (prev true 11 (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) false) v11t12 (peak true) 0 243 = true := by
  decide +kernel

public theorem c1t12 : Good true 11 (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) (v10t12, v11t12) :=
  ⟨(piece h12f0r0),
   (piece h12f1r0)⟩

#print axioms c1t12

end Raw
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
