module

public import Level.Count.Shift.WalshCapsData

/-! # Checking both caps in every aligned window -/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit.Caps

set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at0 : Covers (windowTest radii 0) 0 32 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at32 : Covers (windowTest radii 0) 32 64 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at64 : Covers (windowTest radii 0) 64 96 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at96 : Covers (windowTest radii 0) 96 128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at128 : Covers (windowTest radii 0) 128 160 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at160 : Covers (windowTest radii 0) 160 192 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at192 : Covers (windowTest radii 0) 192 224 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at224 : Covers (windowTest radii 0) 224 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at256 : Covers (windowTest radii 0) 256 288 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at288 : Covers (windowTest radii 0) 288 320 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at320 : Covers (windowTest radii 0) 320 352 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at352 : Covers (windowTest radii 0) 352 384 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at384 : Covers (windowTest radii 0) 384 416 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at416 : Covers (windowTest radii 0) 416 448 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at448 : Covers (windowTest radii 0) 448 480 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows0at480 : Covers (windowTest radii 0) 480 512 :=
  Holds (by decide +kernel)

theorem windows0 : Covers (windowTest radii 0) 0 512 :=
  (Covers.join 256
    (Covers.join 128
    (Covers.join 64
    (Covers.join 32 windows0at0 windows0at32)
    (Covers.join 96 windows0at64 windows0at96))
    (Covers.join 192
    (Covers.join 160 windows0at128 windows0at160)
    (Covers.join 224 windows0at192 windows0at224)))
    (Covers.join 384
    (Covers.join 320
    (Covers.join 288 windows0at256 windows0at288)
    (Covers.join 352 windows0at320 windows0at352))
    (Covers.join 448
    (Covers.join 416 windows0at384 windows0at416)
    (Covers.join 480 windows0at448 windows0at480))))

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at0 : Covers (windowTest radii 1) 0 32 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at32 : Covers (windowTest radii 1) 32 64 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at64 : Covers (windowTest radii 1) 64 96 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at96 : Covers (windowTest radii 1) 96 128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at128 : Covers (windowTest radii 1) 128 160 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at160 : Covers (windowTest radii 1) 160 192 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at192 : Covers (windowTest radii 1) 192 224 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at224 : Covers (windowTest radii 1) 224 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at256 : Covers (windowTest radii 1) 256 288 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at288 : Covers (windowTest radii 1) 288 320 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at320 : Covers (windowTest radii 1) 320 352 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at352 : Covers (windowTest radii 1) 352 384 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at384 : Covers (windowTest radii 1) 384 416 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at416 : Covers (windowTest radii 1) 416 448 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at448 : Covers (windowTest radii 1) 448 480 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows1at480 : Covers (windowTest radii 1) 480 512 :=
  Holds (by decide +kernel)

theorem windows1 : Covers (windowTest radii 1) 0 512 :=
  (Covers.join 256
    (Covers.join 128
    (Covers.join 64
    (Covers.join 32 windows1at0 windows1at32)
    (Covers.join 96 windows1at64 windows1at96))
    (Covers.join 192
    (Covers.join 160 windows1at128 windows1at160)
    (Covers.join 224 windows1at192 windows1at224)))
    (Covers.join 384
    (Covers.join 320
    (Covers.join 288 windows1at256 windows1at288)
    (Covers.join 352 windows1at320 windows1at352))
    (Covers.join 448
    (Covers.join 416 windows1at384 windows1at416)
    (Covers.join 480 windows1at448 windows1at480))))

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at0 : Covers (windowTest radii 2) 0 32 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at32 : Covers (windowTest radii 2) 32 64 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at64 : Covers (windowTest radii 2) 64 96 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at96 : Covers (windowTest radii 2) 96 128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at128 : Covers (windowTest radii 2) 128 160 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at160 : Covers (windowTest radii 2) 160 192 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at192 : Covers (windowTest radii 2) 192 224 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at224 : Covers (windowTest radii 2) 224 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at256 : Covers (windowTest radii 2) 256 288 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at288 : Covers (windowTest radii 2) 288 320 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at320 : Covers (windowTest radii 2) 320 352 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at352 : Covers (windowTest radii 2) 352 384 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at384 : Covers (windowTest radii 2) 384 416 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at416 : Covers (windowTest radii 2) 416 448 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at448 : Covers (windowTest radii 2) 448 480 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem windows2at480 : Covers (windowTest radii 2) 480 512 :=
  Holds (by decide +kernel)

theorem windows2 : Covers (windowTest radii 2) 0 512 :=
  (Covers.join 256
    (Covers.join 128
    (Covers.join 64
    (Covers.join 32 windows2at0 windows2at32)
    (Covers.join 96 windows2at64 windows2at96))
    (Covers.join 192
    (Covers.join 160 windows2at128 windows2at160)
    (Covers.join 224 windows2at192 windows2at224)))
    (Covers.join 384
    (Covers.join 320
    (Covers.join 288 windows2at256 windows2at288)
    (Covers.join 352 windows2at320 windows2at352))
    (Covers.join 448
    (Covers.join 416 windows2at384 windows2at416)
    (Covers.join 480 windows2at448 windows2at480))))

end CollatzLocal.Narrow.Orbit.Caps
end
