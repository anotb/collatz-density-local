module
public import FanTwinQuadSeed
public import FanTwinQuadD0At01
import all FanTwinQuadD0At01

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad.Raw
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500000


private theorem h1f0r0 : sweep 0 (fastPrev false 0 base base base base false) (fastPrev false 0 base base base base true) v00t01 (peak false) 0 243 = true := by
  decide +kernel


private theorem h1f1r0 : sweep 0 (fastPrev false 0 base base base base true) (fastPrev false 0 base base base base false) v01t01 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t01 : Good false 0 base base base base (v00t01, v01t01) :=
  ⟨(fastPiece (s:=false) h1f0r0),
   (fastPiece (s:=true) h1f1r0)⟩

#print axioms c0t01


private theorem h2f0r0 : sweep 1 (fastPrev false 1 (v00t01, v01t01) base base base false) (fastPrev false 1 (v00t01, v01t01) base base base true) v00t02 (peak false) 0 243 = true := by
  decide +kernel


private theorem h2f1r0 : sweep 1 (fastPrev false 1 (v00t01, v01t01) base base base true) (fastPrev false 1 (v00t01, v01t01) base base base false) v01t02 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t02 : Good false 1 (v00t01, v01t01) base base base (v00t02, v01t02) :=
  ⟨(fastPiece (s:=false) h2f0r0),
   (fastPiece (s:=true) h2f1r0)⟩

#print axioms c0t02


private theorem h3f0r0 : sweep 2 (fastPrev false 2 (v00t02, v01t02) (v00t01, v01t01) base base false) (fastPrev false 2 (v00t02, v01t02) (v00t01, v01t01) base base true) v00t03 (peak false) 0 243 = true := by
  decide +kernel


private theorem h3f1r0 : sweep 2 (fastPrev false 2 (v00t02, v01t02) (v00t01, v01t01) base base true) (fastPrev false 2 (v00t02, v01t02) (v00t01, v01t01) base base false) v01t03 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t03 : Good false 2 (v00t02, v01t02) (v00t01, v01t01) base base (v00t03, v01t03) :=
  ⟨(fastPiece (s:=false) h3f0r0),
   (fastPiece (s:=true) h3f1r0)⟩

#print axioms c0t03


private theorem h4f0r0 : sweep 3 (fastPrev false 3 (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) base false) (fastPrev false 3 (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) base true) v00t04 (peak false) 0 243 = true := by
  decide +kernel


private theorem h4f1r0 : sweep 3 (fastPrev false 3 (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) base true) (fastPrev false 3 (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) base false) v01t04 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t04 : Good false 3 (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) base (v00t04, v01t04) :=
  ⟨(fastPiece (s:=false) h4f0r0),
   (fastPiece (s:=true) h4f1r0)⟩

#print axioms c0t04


private theorem h5f0r0 : sweep 4 (prev false 4 (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) false) (prev false 4 (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) true) v00t05 (peak false) 0 243 = true := by
  decide +kernel


private theorem h5f1r0 : sweep 4 (prev false 4 (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) true) (prev false 4 (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) false) v01t05 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t05 : Good false 4 (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) (v00t05, v01t05) :=
  ⟨(piece h5f0r0),
   (piece h5f1r0)⟩

#print axioms c0t05


private theorem h6f0r0 : sweep 5 (prev false 5 (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) false) (prev false 5 (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) true) v00t06 (peak false) 0 243 = true := by
  decide +kernel


private theorem h6f1r0 : sweep 5 (prev false 5 (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) true) (prev false 5 (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) false) v01t06 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t06 : Good false 5 (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) (v00t06, v01t06) :=
  ⟨(piece h6f0r0),
   (piece h6f1r0)⟩

#print axioms c0t06


private theorem h7f0r0 : sweep 6 (prev false 6 (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) false) (prev false 6 (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) true) v00t07 (peak false) 0 243 = true := by
  decide +kernel


private theorem h7f1r0 : sweep 6 (prev false 6 (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) true) (prev false 6 (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) false) v01t07 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t07 : Good false 6 (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) (v00t07, v01t07) :=
  ⟨(piece h7f0r0),
   (piece h7f1r0)⟩

#print axioms c0t07


private theorem h8f0r0 : sweep 7 (prev false 7 (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) false) (prev false 7 (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) true) v00t08 (peak false) 0 243 = true := by
  decide +kernel


private theorem h8f1r0 : sweep 7 (prev false 7 (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) true) (prev false 7 (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) false) v01t08 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t08 : Good false 7 (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) (v00t08, v01t08) :=
  ⟨(piece h8f0r0),
   (piece h8f1r0)⟩

#print axioms c0t08


private theorem h9f0r0 : sweep 8 (prev false 8 (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) false) (prev false 8 (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) true) v00t09 (peak false) 0 243 = true := by
  decide +kernel


private theorem h9f1r0 : sweep 8 (prev false 8 (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) true) (prev false 8 (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) false) v01t09 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t09 : Good false 8 (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) (v00t09, v01t09) :=
  ⟨(piece h9f0r0),
   (piece h9f1r0)⟩

#print axioms c0t09


private theorem h10f0r0 : sweep 9 (prev false 9 (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) false) (prev false 9 (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) true) v00t10 (peak false) 0 243 = true := by
  decide +kernel


private theorem h10f1r0 : sweep 9 (prev false 9 (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) true) (prev false 9 (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) false) v01t10 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t10 : Good false 9 (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) (v00t10, v01t10) :=
  ⟨(piece h10f0r0),
   (piece h10f1r0)⟩

#print axioms c0t10


private theorem h11f0r0 : sweep 10 (prev false 10 (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) false) (prev false 10 (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) true) v00t11 (peak false) 0 243 = true := by
  decide +kernel


private theorem h11f1r0 : sweep 10 (prev false 10 (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) true) (prev false 10 (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) false) v01t11 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t11 : Good false 10 (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) (v00t11, v01t11) :=
  ⟨(piece h11f0r0),
   (piece h11f1r0)⟩

#print axioms c0t11


private theorem h12f0r0 : sweep 11 (prev false 11 (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) false) (prev false 11 (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) true) v00t12 (peak false) 0 243 = true := by
  decide +kernel


private theorem h12f1r0 : sweep 11 (prev false 11 (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) true) (prev false 11 (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) false) v01t12 (peak false) 0 243 = true := by
  decide +kernel

public theorem c0t12 : Good false 11 (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) (v00t12, v01t12) :=
  ⟨(piece h12f0r0),
   (piece h12f1r0)⟩

#print axioms c0t12

end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad.Raw
