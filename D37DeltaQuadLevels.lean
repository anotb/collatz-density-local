module
public import D37DeltaQuadRow0
public import D37DeltaQuadRow3072
public import D37DeltaQuadRow6144
public import D37DeltaQuadRow9216
public import D37DeltaQuadRow12288
public import D37DeltaQuadRow15360
public import D37DeltaQuadRow18432
public import D37DeltaQuadRow21504
public import D37DeltaQuadRow24576

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem allRows : Lite.pack (test table) 0 26908 = true :=
  (Ladder.pair (f:=(test table)) (a:=0) (b:=24576) (n:=24576) (m:=2332) rfl (Ladder.pair (f:=(test table)) (a:=0) (b:=12288) (n:=12288) (m:=12288) rfl (Ladder.pair (f:=(test table)) (a:=0) (b:=6144) (n:=6144) (m:=6144) rfl (Ladder.pair (f:=(test table)) (a:=0) (b:=3072) (n:=3072) (m:=3072) rfl line0 line3072) (Ladder.pair (f:=(test table)) (a:=6144) (b:=9216) (n:=3072) (m:=3072) rfl line6144 line9216)) (Ladder.pair (f:=(test table)) (a:=12288) (b:=18432) (n:=6144) (m:=6144) rfl (Ladder.pair (f:=(test table)) (a:=12288) (b:=15360) (n:=3072) (m:=3072) rfl line12288 line15360) (Ladder.pair (f:=(test table)) (a:=18432) (b:=21504) (n:=3072) (m:=3072) rfl line18432 line21504))) line24576)

#print axioms allRows
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
