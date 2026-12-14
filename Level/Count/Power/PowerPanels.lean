module

public import Level.Count.Power.PowerData

/-! # Sliding windows of 432 coefficients -/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit

set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels0at0 : Covers (panelTest chunkData 0) 0 128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels0at128 : Covers (panelTest chunkData 0) 128 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels0at256 : Covers (panelTest chunkData 0) 256 384 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels0at384 : Covers (panelTest chunkData 0) 384 512 :=
  Holds (by decide +kernel)

theorem panels0 : Covers (panelTest chunkData 0) 0 512 :=
  (Covers.join 256
    (Covers.join 128 panels0at0 panels0at128)
    (Covers.join 384 panels0at256 panels0at384))

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels1at0 : Covers (panelTest chunkData 1) 0 128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels1at128 : Covers (panelTest chunkData 1) 128 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels1at256 : Covers (panelTest chunkData 1) 256 384 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels1at384 : Covers (panelTest chunkData 1) 384 512 :=
  Holds (by decide +kernel)

theorem panels1 : Covers (panelTest chunkData 1) 0 512 :=
  (Covers.join 256
    (Covers.join 128 panels1at0 panels1at128)
    (Covers.join 384 panels1at256 panels1at384))

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels2at0 : Covers (panelTest chunkData 2) 0 128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels2at128 : Covers (panelTest chunkData 2) 128 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels2at256 : Covers (panelTest chunkData 2) 256 384 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- This comparison checks a bounded piece of the fixed-point orbit.
private theorem panels2at384 : Covers (panelTest chunkData 2) 384 512 :=
  Holds (by decide +kernel)

theorem panels2 : Covers (panelTest chunkData 2) 0 512 :=
  (Covers.join 256
    (Covers.join 128 panels2at0 panels2at128)
    (Covers.join 384 panels2at256 panels2at384))

end CollatzLocal.Narrow.Orbit
end
