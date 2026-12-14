module

public import Level.Count.Power.PowerData

/-! # Local energy in degree 1 -/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit

set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at0 : Covers (chunkTest rowData chunkData 1) 0 32 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at32 : Covers (chunkTest rowData chunkData 1) 32 64 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at64 : Covers (chunkTest rowData chunkData 1) 64 96 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at96 : Covers (chunkTest rowData chunkData 1) 96 128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at128 : Covers (chunkTest rowData chunkData 1) 128 160 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at160 : Covers (chunkTest rowData chunkData 1) 160 192 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at192 : Covers (chunkTest rowData chunkData 1) 192 224 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at224 : Covers (chunkTest rowData chunkData 1) 224 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at256 : Covers (chunkTest rowData chunkData 1) 256 288 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at288 : Covers (chunkTest rowData chunkData 1) 288 320 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at320 : Covers (chunkTest rowData chunkData 1) 320 352 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at352 : Covers (chunkTest rowData chunkData 1) 352 384 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at384 : Covers (chunkTest rowData chunkData 1) 384 416 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at416 : Covers (chunkTest rowData chunkData 1) 416 448 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at448 : Covers (chunkTest rowData chunkData 1) 448 480 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at480 : Covers (chunkTest rowData chunkData 1) 480 512 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at512 : Covers (chunkTest rowData chunkData 1) 512 544 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at544 : Covers (chunkTest rowData chunkData 1) 544 576 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at576 : Covers (chunkTest rowData chunkData 1) 576 608 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at608 : Covers (chunkTest rowData chunkData 1) 608 640 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at640 : Covers (chunkTest rowData chunkData 1) 640 672 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at672 : Covers (chunkTest rowData chunkData 1) 672 704 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at704 : Covers (chunkTest rowData chunkData 1) 704 736 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at736 : Covers (chunkTest rowData chunkData 1) 736 768 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at768 : Covers (chunkTest rowData chunkData 1) 768 800 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at800 : Covers (chunkTest rowData chunkData 1) 800 832 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at832 : Covers (chunkTest rowData chunkData 1) 832 864 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at864 : Covers (chunkTest rowData chunkData 1) 864 896 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at896 : Covers (chunkTest rowData chunkData 1) 896 928 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at928 : Covers (chunkTest rowData chunkData 1) 928 960 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at960 : Covers (chunkTest rowData chunkData 1) 960 992 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks1at992 : Covers (chunkTest rowData chunkData 1) 992 1024 :=
  Holds (by decide +kernel)

theorem chunks1 : Covers (chunkTest rowData chunkData 1) 0 1024 :=
  (Covers.join 512
    (Covers.join 256
    (Covers.join 128
    (Covers.join 64
    (Covers.join 32 chunks1at0 chunks1at32)
    (Covers.join 96 chunks1at64 chunks1at96))
    (Covers.join 192
    (Covers.join 160 chunks1at128 chunks1at160)
    (Covers.join 224 chunks1at192 chunks1at224)))
    (Covers.join 384
    (Covers.join 320
    (Covers.join 288 chunks1at256 chunks1at288)
    (Covers.join 352 chunks1at320 chunks1at352))
    (Covers.join 448
    (Covers.join 416 chunks1at384 chunks1at416)
    (Covers.join 480 chunks1at448 chunks1at480))))
    (Covers.join 768
    (Covers.join 640
    (Covers.join 576
    (Covers.join 544 chunks1at512 chunks1at544)
    (Covers.join 608 chunks1at576 chunks1at608))
    (Covers.join 704
    (Covers.join 672 chunks1at640 chunks1at672)
    (Covers.join 736 chunks1at704 chunks1at736)))
    (Covers.join 896
    (Covers.join 832
    (Covers.join 800 chunks1at768 chunks1at800)
    (Covers.join 864 chunks1at832 chunks1at864))
    (Covers.join 960
    (Covers.join 928 chunks1at896 chunks1at928)
    (Covers.join 992 chunks1at960 chunks1at992)))))

end CollatzLocal.Narrow.Orbit
end
