module

public import Level.Count.Shift.WalshCapsData

public import Level.Count.Power.PowerData

/-! # Upper radii in degree 1 -/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit.Caps

set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at0 : Covers (rootTest rowData radii 1) 0 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at256 : Covers (rootTest rowData radii 1) 256 512 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at512 : Covers (rootTest rowData radii 1) 512 768 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at768 : Covers (rootTest rowData radii 1) 768 1024 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at1024 : Covers (rootTest rowData radii 1) 1024 1280 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at1280 : Covers (rootTest rowData radii 1) 1280 1536 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at1536 : Covers (rootTest rowData radii 1) 1536 1792 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at1792 : Covers (rootTest rowData radii 1) 1792 2048 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at2048 : Covers (rootTest rowData radii 1) 2048 2304 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at2304 : Covers (rootTest rowData radii 1) 2304 2560 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at2560 : Covers (rootTest rowData radii 1) 2560 2816 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at2816 : Covers (rootTest rowData radii 1) 2816 3072 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at3072 : Covers (rootTest rowData radii 1) 3072 3328 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at3328 : Covers (rootTest rowData radii 1) 3328 3584 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at3584 : Covers (rootTest rowData radii 1) 3584 3840 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at3840 : Covers (rootTest rowData radii 1) 3840 4096 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at4096 : Covers (rootTest rowData radii 1) 4096 4352 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at4352 : Covers (rootTest rowData radii 1) 4352 4608 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at4608 : Covers (rootTest rowData radii 1) 4608 4864 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at4864 : Covers (rootTest rowData radii 1) 4864 5120 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at5120 : Covers (rootTest rowData radii 1) 5120 5376 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at5376 : Covers (rootTest rowData radii 1) 5376 5632 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at5632 : Covers (rootTest rowData radii 1) 5632 5888 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at5888 : Covers (rootTest rowData radii 1) 5888 6144 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at6144 : Covers (rootTest rowData radii 1) 6144 6400 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at6400 : Covers (rootTest rowData radii 1) 6400 6656 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at6656 : Covers (rootTest rowData radii 1) 6656 6912 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at6912 : Covers (rootTest rowData radii 1) 6912 7168 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at7168 : Covers (rootTest rowData radii 1) 7168 7424 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at7424 : Covers (rootTest rowData radii 1) 7424 7680 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at7680 : Covers (rootTest rowData radii 1) 7680 7936 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at7936 : Covers (rootTest rowData radii 1) 7936 8192 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at8192 : Covers (rootTest rowData radii 1) 8192 8448 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at8448 : Covers (rootTest rowData radii 1) 8448 8704 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at8704 : Covers (rootTest rowData radii 1) 8704 8960 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at8960 : Covers (rootTest rowData radii 1) 8960 9216 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at9216 : Covers (rootTest rowData radii 1) 9216 9472 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at9472 : Covers (rootTest rowData radii 1) 9472 9728 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at9728 : Covers (rootTest rowData radii 1) 9728 9984 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at9984 : Covers (rootTest rowData radii 1) 9984 10240 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at10240 : Covers (rootTest rowData radii 1) 10240 10496 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at10496 : Covers (rootTest rowData radii 1) 10496 10752 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at10752 : Covers (rootTest rowData radii 1) 10752 11008 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at11008 : Covers (rootTest rowData radii 1) 11008 11264 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at11264 : Covers (rootTest rowData radii 1) 11264 11520 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at11520 : Covers (rootTest rowData radii 1) 11520 11776 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at11776 : Covers (rootTest rowData radii 1) 11776 12032 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at12032 : Covers (rootTest rowData radii 1) 12032 12288 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at12288 : Covers (rootTest rowData radii 1) 12288 12544 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at12544 : Covers (rootTest rowData radii 1) 12544 12800 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at12800 : Covers (rootTest rowData radii 1) 12800 13056 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at13056 : Covers (rootTest rowData radii 1) 13056 13312 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at13312 : Covers (rootTest rowData radii 1) 13312 13568 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at13568 : Covers (rootTest rowData radii 1) 13568 13824 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at13824 : Covers (rootTest rowData radii 1) 13824 14080 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at14080 : Covers (rootTest rowData radii 1) 14080 14336 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at14336 : Covers (rootTest rowData radii 1) 14336 14592 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at14592 : Covers (rootTest rowData radii 1) 14592 14848 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at14848 : Covers (rootTest rowData radii 1) 14848 15104 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at15104 : Covers (rootTest rowData radii 1) 15104 15360 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at15360 : Covers (rootTest rowData radii 1) 15360 15616 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at15616 : Covers (rootTest rowData radii 1) 15616 15872 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at15872 : Covers (rootTest rowData radii 1) 15872 16128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots1at16128 : Covers (rootTest rowData radii 1) 16128 16384 :=
  Holds (by decide +kernel)

theorem roots1 : Covers (rootTest rowData radii 1) 0 16384 :=
  (Covers.join 8192
    (Covers.join 4096
    (Covers.join 2048
    (Covers.join 1024
    (Covers.join 512
    (Covers.join 256 roots1at0 roots1at256)
    (Covers.join 768 roots1at512 roots1at768))
    (Covers.join 1536
    (Covers.join 1280 roots1at1024 roots1at1280)
    (Covers.join 1792 roots1at1536 roots1at1792)))
    (Covers.join 3072
    (Covers.join 2560
    (Covers.join 2304 roots1at2048 roots1at2304)
    (Covers.join 2816 roots1at2560 roots1at2816))
    (Covers.join 3584
    (Covers.join 3328 roots1at3072 roots1at3328)
    (Covers.join 3840 roots1at3584 roots1at3840))))
    (Covers.join 6144
    (Covers.join 5120
    (Covers.join 4608
    (Covers.join 4352 roots1at4096 roots1at4352)
    (Covers.join 4864 roots1at4608 roots1at4864))
    (Covers.join 5632
    (Covers.join 5376 roots1at5120 roots1at5376)
    (Covers.join 5888 roots1at5632 roots1at5888)))
    (Covers.join 7168
    (Covers.join 6656
    (Covers.join 6400 roots1at6144 roots1at6400)
    (Covers.join 6912 roots1at6656 roots1at6912))
    (Covers.join 7680
    (Covers.join 7424 roots1at7168 roots1at7424)
    (Covers.join 7936 roots1at7680 roots1at7936)))))
    (Covers.join 12288
    (Covers.join 10240
    (Covers.join 9216
    (Covers.join 8704
    (Covers.join 8448 roots1at8192 roots1at8448)
    (Covers.join 8960 roots1at8704 roots1at8960))
    (Covers.join 9728
    (Covers.join 9472 roots1at9216 roots1at9472)
    (Covers.join 9984 roots1at9728 roots1at9984)))
    (Covers.join 11264
    (Covers.join 10752
    (Covers.join 10496 roots1at10240 roots1at10496)
    (Covers.join 11008 roots1at10752 roots1at11008))
    (Covers.join 11776
    (Covers.join 11520 roots1at11264 roots1at11520)
    (Covers.join 12032 roots1at11776 roots1at12032))))
    (Covers.join 14336
    (Covers.join 13312
    (Covers.join 12800
    (Covers.join 12544 roots1at12288 roots1at12544)
    (Covers.join 13056 roots1at12800 roots1at13056))
    (Covers.join 13824
    (Covers.join 13568 roots1at13312 roots1at13568)
    (Covers.join 14080 roots1at13824 roots1at14080)))
    (Covers.join 15360
    (Covers.join 14848
    (Covers.join 14592 roots1at14336 roots1at14592)
    (Covers.join 15104 roots1at14848 roots1at15104))
    (Covers.join 15872
    (Covers.join 15616 roots1at15360 roots1at15616)
    (Covers.join 16128 roots1at15872 roots1at16128))))))

end CollatzLocal.Narrow.Orbit.Caps
end
