module

public import Level.Count.Power.PowerData

/-! # Local energy in degree 2 -/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit

set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at0 : Covers (chunkTest rowData chunkData 2) 0 32 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at32 : Covers (chunkTest rowData chunkData 2) 32 64 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at64 : Covers (chunkTest rowData chunkData 2) 64 96 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at96 : Covers (chunkTest rowData chunkData 2) 96 128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at128 : Covers (chunkTest rowData chunkData 2) 128 160 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at160 : Covers (chunkTest rowData chunkData 2) 160 192 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at192 : Covers (chunkTest rowData chunkData 2) 192 224 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at224 : Covers (chunkTest rowData chunkData 2) 224 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at256 : Covers (chunkTest rowData chunkData 2) 256 288 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at288 : Covers (chunkTest rowData chunkData 2) 288 320 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at320 : Covers (chunkTest rowData chunkData 2) 320 352 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at352 : Covers (chunkTest rowData chunkData 2) 352 384 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at384 : Covers (chunkTest rowData chunkData 2) 384 416 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at416 : Covers (chunkTest rowData chunkData 2) 416 448 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at448 : Covers (chunkTest rowData chunkData 2) 448 480 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at480 : Covers (chunkTest rowData chunkData 2) 480 512 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at512 : Covers (chunkTest rowData chunkData 2) 512 544 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at544 : Covers (chunkTest rowData chunkData 2) 544 576 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at576 : Covers (chunkTest rowData chunkData 2) 576 608 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at608 : Covers (chunkTest rowData chunkData 2) 608 640 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at640 : Covers (chunkTest rowData chunkData 2) 640 672 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at672 : Covers (chunkTest rowData chunkData 2) 672 704 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at704 : Covers (chunkTest rowData chunkData 2) 704 736 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at736 : Covers (chunkTest rowData chunkData 2) 736 768 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at768 : Covers (chunkTest rowData chunkData 2) 768 800 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at800 : Covers (chunkTest rowData chunkData 2) 800 832 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at832 : Covers (chunkTest rowData chunkData 2) 832 864 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at864 : Covers (chunkTest rowData chunkData 2) 864 896 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at896 : Covers (chunkTest rowData chunkData 2) 896 928 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at928 : Covers (chunkTest rowData chunkData 2) 928 960 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at960 : Covers (chunkTest rowData chunkData 2) 960 992 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks2at992 : Covers (chunkTest rowData chunkData 2) 992 1024 :=
  Holds (by decide +kernel)

theorem chunks2 : Covers (chunkTest rowData chunkData 2) 0 1024 :=
  (Covers.join 512
    (Covers.join 256
    (Covers.join 128
    (Covers.join 64
    (Covers.join 32 chunks2at0 chunks2at32)
    (Covers.join 96 chunks2at64 chunks2at96))
    (Covers.join 192
    (Covers.join 160 chunks2at128 chunks2at160)
    (Covers.join 224 chunks2at192 chunks2at224)))
    (Covers.join 384
    (Covers.join 320
    (Covers.join 288 chunks2at256 chunks2at288)
    (Covers.join 352 chunks2at320 chunks2at352))
    (Covers.join 448
    (Covers.join 416 chunks2at384 chunks2at416)
    (Covers.join 480 chunks2at448 chunks2at480))))
    (Covers.join 768
    (Covers.join 640
    (Covers.join 576
    (Covers.join 544 chunks2at512 chunks2at544)
    (Covers.join 608 chunks2at576 chunks2at608))
    (Covers.join 704
    (Covers.join 672 chunks2at640 chunks2at672)
    (Covers.join 736 chunks2at704 chunks2at736)))
    (Covers.join 896
    (Covers.join 832
    (Covers.join 800 chunks2at768 chunks2at800)
    (Covers.join 864 chunks2at832 chunks2at864))
    (Covers.join 960
    (Covers.join 928 chunks2at896 chunks2at928)
    (Covers.join 992 chunks2at960 chunks2at992)))))

end CollatzLocal.Narrow.Orbit
end
