module

public import Level.Count.Power.PowerData

/-! # Checking the twelve-step checkpoint -/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit

set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed0at0 : Covers (rowTest rowData 0) 0 512 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed0at512 : Covers (rowTest rowData 0) 512 1024 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed0at1024 : Covers (rowTest rowData 0) 1024 1536 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed0at1536 : Covers (rowTest rowData 0) 1536 2048 :=
  Holds (by decide +kernel)

theorem signed0 : Covers (rowTest rowData 0) 0 2048 :=
  (Covers.join 1024
    (Covers.join 512 signed0at0 signed0at512)
    (Covers.join 1536 signed0at1024 signed0at1536))

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed1at0 : Covers (rowTest rowData 1) 0 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed1at256 : Covers (rowTest rowData 1) 256 512 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed1at512 : Covers (rowTest rowData 1) 512 768 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed1at768 : Covers (rowTest rowData 1) 768 1024 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed1at1024 : Covers (rowTest rowData 1) 1024 1280 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed1at1280 : Covers (rowTest rowData 1) 1280 1536 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed1at1536 : Covers (rowTest rowData 1) 1536 1792 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed1at1792 : Covers (rowTest rowData 1) 1792 2048 :=
  Holds (by decide +kernel)

theorem signed1 : Covers (rowTest rowData 1) 0 2048 :=
  (Covers.join 1024
    (Covers.join 512
    (Covers.join 256 signed1at0 signed1at256)
    (Covers.join 768 signed1at512 signed1at768))
    (Covers.join 1536
    (Covers.join 1280 signed1at1024 signed1at1280)
    (Covers.join 1792 signed1at1536 signed1at1792)))

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at0 : Covers (rowTest rowData 2) 0 128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at128 : Covers (rowTest rowData 2) 128 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at256 : Covers (rowTest rowData 2) 256 384 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at384 : Covers (rowTest rowData 2) 384 512 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at512 : Covers (rowTest rowData 2) 512 640 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at640 : Covers (rowTest rowData 2) 640 768 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at768 : Covers (rowTest rowData 2) 768 896 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at896 : Covers (rowTest rowData 2) 896 1024 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at1024 : Covers (rowTest rowData 2) 1024 1152 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at1152 : Covers (rowTest rowData 2) 1152 1280 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at1280 : Covers (rowTest rowData 2) 1280 1408 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at1408 : Covers (rowTest rowData 2) 1408 1536 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at1536 : Covers (rowTest rowData 2) 1536 1664 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at1664 : Covers (rowTest rowData 2) 1664 1792 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at1792 : Covers (rowTest rowData 2) 1792 1920 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem signed2at1920 : Covers (rowTest rowData 2) 1920 2048 :=
  Holds (by decide +kernel)

theorem signed2 : Covers (rowTest rowData 2) 0 2048 :=
  (Covers.join 1024
    (Covers.join 512
    (Covers.join 256
    (Covers.join 128 signed2at0 signed2at128)
    (Covers.join 384 signed2at256 signed2at384))
    (Covers.join 768
    (Covers.join 640 signed2at512 signed2at640)
    (Covers.join 896 signed2at768 signed2at896)))
    (Covers.join 1536
    (Covers.join 1280
    (Covers.join 1152 signed2at1024 signed2at1152)
    (Covers.join 1408 signed2at1280 signed2at1408))
    (Covers.join 1792
    (Covers.join 1664 signed2at1536 signed2at1664)
    (Covers.join 1920 signed2at1792 signed2at1920))))

end CollatzLocal.Narrow.Orbit
end
