module

public import Level.Count.Power.PowerData

/-! # Local energy in degree 0 -/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit

set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at0 : Covers (chunkTest rowData chunkData 0) 0 64 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at64 : Covers (chunkTest rowData chunkData 0) 64 128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at128 : Covers (chunkTest rowData chunkData 0) 128 192 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at192 : Covers (chunkTest rowData chunkData 0) 192 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at256 : Covers (chunkTest rowData chunkData 0) 256 320 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at320 : Covers (chunkTest rowData chunkData 0) 320 384 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at384 : Covers (chunkTest rowData chunkData 0) 384 448 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at448 : Covers (chunkTest rowData chunkData 0) 448 512 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at512 : Covers (chunkTest rowData chunkData 0) 512 576 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at576 : Covers (chunkTest rowData chunkData 0) 576 640 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at640 : Covers (chunkTest rowData chunkData 0) 640 704 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at704 : Covers (chunkTest rowData chunkData 0) 704 768 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at768 : Covers (chunkTest rowData chunkData 0) 768 832 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at832 : Covers (chunkTest rowData chunkData 0) 832 896 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at896 : Covers (chunkTest rowData chunkData 0) 896 960 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem chunks0at960 : Covers (chunkTest rowData chunkData 0) 960 1024 :=
  Holds (by decide +kernel)

theorem chunks0 : Covers (chunkTest rowData chunkData 0) 0 1024 :=
  (Covers.join 512
    (Covers.join 256
    (Covers.join 128
    (Covers.join 64 chunks0at0 chunks0at64)
    (Covers.join 192 chunks0at128 chunks0at192))
    (Covers.join 384
    (Covers.join 320 chunks0at256 chunks0at320)
    (Covers.join 448 chunks0at384 chunks0at448)))
    (Covers.join 768
    (Covers.join 640
    (Covers.join 576 chunks0at512 chunks0at576)
    (Covers.join 704 chunks0at640 chunks0at704))
    (Covers.join 896
    (Covers.join 832 chunks0at768 chunks0at832)
    (Covers.join 960 chunks0at896 chunks0at960))))

end CollatzLocal.Narrow.Orbit
end
