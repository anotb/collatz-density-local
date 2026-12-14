module

public import Level.Count.Shift.WalshCapsData

public import Level.Count.Power.PowerData

/-! # Upper radii in degree 0 -/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit.Caps

set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at0 : Covers (rootTest rowData radii 0) 0 512 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at512 : Covers (rootTest rowData radii 0) 512 1024 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at1024 : Covers (rootTest rowData radii 0) 1024 1536 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at1536 : Covers (rootTest rowData radii 0) 1536 2048 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at2048 : Covers (rootTest rowData radii 0) 2048 2560 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at2560 : Covers (rootTest rowData radii 0) 2560 3072 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at3072 : Covers (rootTest rowData radii 0) 3072 3584 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at3584 : Covers (rootTest rowData radii 0) 3584 4096 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at4096 : Covers (rootTest rowData radii 0) 4096 4608 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at4608 : Covers (rootTest rowData radii 0) 4608 5120 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at5120 : Covers (rootTest rowData radii 0) 5120 5632 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at5632 : Covers (rootTest rowData radii 0) 5632 6144 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at6144 : Covers (rootTest rowData radii 0) 6144 6656 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at6656 : Covers (rootTest rowData radii 0) 6656 7168 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at7168 : Covers (rootTest rowData radii 0) 7168 7680 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at7680 : Covers (rootTest rowData radii 0) 7680 8192 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at8192 : Covers (rootTest rowData radii 0) 8192 8704 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at8704 : Covers (rootTest rowData radii 0) 8704 9216 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at9216 : Covers (rootTest rowData radii 0) 9216 9728 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at9728 : Covers (rootTest rowData radii 0) 9728 10240 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at10240 : Covers (rootTest rowData radii 0) 10240 10752 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at10752 : Covers (rootTest rowData radii 0) 10752 11264 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at11264 : Covers (rootTest rowData radii 0) 11264 11776 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at11776 : Covers (rootTest rowData radii 0) 11776 12288 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at12288 : Covers (rootTest rowData radii 0) 12288 12800 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at12800 : Covers (rootTest rowData radii 0) 12800 13312 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at13312 : Covers (rootTest rowData radii 0) 13312 13824 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at13824 : Covers (rootTest rowData radii 0) 13824 14336 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at14336 : Covers (rootTest rowData radii 0) 14336 14848 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at14848 : Covers (rootTest rowData radii 0) 14848 15360 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at15360 : Covers (rootTest rowData radii 0) 15360 15872 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots0at15872 : Covers (rootTest rowData radii 0) 15872 16384 :=
  Holds (by decide +kernel)

theorem roots0 : Covers (rootTest rowData radii 0) 0 16384 :=
  (Covers.join 8192
    (Covers.join 4096
    (Covers.join 2048
    (Covers.join 1024
    (Covers.join 512 roots0at0 roots0at512)
    (Covers.join 1536 roots0at1024 roots0at1536))
    (Covers.join 3072
    (Covers.join 2560 roots0at2048 roots0at2560)
    (Covers.join 3584 roots0at3072 roots0at3584)))
    (Covers.join 6144
    (Covers.join 5120
    (Covers.join 4608 roots0at4096 roots0at4608)
    (Covers.join 5632 roots0at5120 roots0at5632))
    (Covers.join 7168
    (Covers.join 6656 roots0at6144 roots0at6656)
    (Covers.join 7680 roots0at7168 roots0at7680))))
    (Covers.join 12288
    (Covers.join 10240
    (Covers.join 9216
    (Covers.join 8704 roots0at8192 roots0at8704)
    (Covers.join 9728 roots0at9216 roots0at9728))
    (Covers.join 11264
    (Covers.join 10752 roots0at10240 roots0at10752)
    (Covers.join 11776 roots0at11264 roots0at11776)))
    (Covers.join 14336
    (Covers.join 13312
    (Covers.join 12800 roots0at12288 roots0at12800)
    (Covers.join 13824 roots0at13312 roots0at13824))
    (Covers.join 15360
    (Covers.join 14848 roots0at14336 roots0at14848)
    (Covers.join 15872 roots0at15360 roots0at15872)))))

end CollatzLocal.Narrow.Orbit.Caps
end
