module

public import Level.Count.Shift.WalshCapsData

public import Level.Count.Power.PowerData

/-! # Upper radii in degree 2 -/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit.Caps

set_option maxRecDepth 10000

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at0 : Covers (rootTest rowData radii 2) 0 256 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at256 : Covers (rootTest rowData radii 2) 256 512 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at512 : Covers (rootTest rowData radii 2) 512 768 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at768 : Covers (rootTest rowData radii 2) 768 1024 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at1024 : Covers (rootTest rowData radii 2) 1024 1280 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at1280 : Covers (rootTest rowData radii 2) 1280 1536 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at1536 : Covers (rootTest rowData radii 2) 1536 1792 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at1792 : Covers (rootTest rowData radii 2) 1792 2048 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at2048 : Covers (rootTest rowData radii 2) 2048 2304 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at2304 : Covers (rootTest rowData radii 2) 2304 2560 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at2560 : Covers (rootTest rowData radii 2) 2560 2816 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at2816 : Covers (rootTest rowData radii 2) 2816 3072 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at3072 : Covers (rootTest rowData radii 2) 3072 3328 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at3328 : Covers (rootTest rowData radii 2) 3328 3584 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at3584 : Covers (rootTest rowData radii 2) 3584 3840 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at3840 : Covers (rootTest rowData radii 2) 3840 4096 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at4096 : Covers (rootTest rowData radii 2) 4096 4352 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at4352 : Covers (rootTest rowData radii 2) 4352 4608 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at4608 : Covers (rootTest rowData radii 2) 4608 4864 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at4864 : Covers (rootTest rowData radii 2) 4864 5120 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at5120 : Covers (rootTest rowData radii 2) 5120 5376 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at5376 : Covers (rootTest rowData radii 2) 5376 5632 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at5632 : Covers (rootTest rowData radii 2) 5632 5888 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at5888 : Covers (rootTest rowData radii 2) 5888 6144 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at6144 : Covers (rootTest rowData radii 2) 6144 6400 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at6400 : Covers (rootTest rowData radii 2) 6400 6656 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at6656 : Covers (rootTest rowData radii 2) 6656 6912 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at6912 : Covers (rootTest rowData radii 2) 6912 7168 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at7168 : Covers (rootTest rowData radii 2) 7168 7424 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at7424 : Covers (rootTest rowData radii 2) 7424 7680 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at7680 : Covers (rootTest rowData radii 2) 7680 7936 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at7936 : Covers (rootTest rowData radii 2) 7936 8192 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at8192 : Covers (rootTest rowData radii 2) 8192 8448 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at8448 : Covers (rootTest rowData radii 2) 8448 8704 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at8704 : Covers (rootTest rowData radii 2) 8704 8960 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at8960 : Covers (rootTest rowData radii 2) 8960 9216 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at9216 : Covers (rootTest rowData radii 2) 9216 9472 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at9472 : Covers (rootTest rowData radii 2) 9472 9728 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at9728 : Covers (rootTest rowData radii 2) 9728 9984 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at9984 : Covers (rootTest rowData radii 2) 9984 10240 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at10240 : Covers (rootTest rowData radii 2) 10240 10496 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at10496 : Covers (rootTest rowData radii 2) 10496 10752 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at10752 : Covers (rootTest rowData radii 2) 10752 11008 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at11008 : Covers (rootTest rowData radii 2) 11008 11264 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at11264 : Covers (rootTest rowData radii 2) 11264 11520 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at11520 : Covers (rootTest rowData radii 2) 11520 11776 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at11776 : Covers (rootTest rowData radii 2) 11776 12032 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at12032 : Covers (rootTest rowData radii 2) 12032 12288 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at12288 : Covers (rootTest rowData radii 2) 12288 12544 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at12544 : Covers (rootTest rowData radii 2) 12544 12800 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at12800 : Covers (rootTest rowData radii 2) 12800 13056 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at13056 : Covers (rootTest rowData radii 2) 13056 13312 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at13312 : Covers (rootTest rowData radii 2) 13312 13568 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at13568 : Covers (rootTest rowData radii 2) 13568 13824 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at13824 : Covers (rootTest rowData radii 2) 13824 14080 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at14080 : Covers (rootTest rowData radii 2) 14080 14336 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at14336 : Covers (rootTest rowData radii 2) 14336 14592 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at14592 : Covers (rootTest rowData radii 2) 14592 14848 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at14848 : Covers (rootTest rowData radii 2) 14848 15104 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at15104 : Covers (rootTest rowData radii 2) 15104 15360 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at15360 : Covers (rootTest rowData radii 2) 15360 15616 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at15616 : Covers (rootTest rowData radii 2) 15616 15872 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at15872 : Covers (rootTest rowData radii 2) 15872 16128 :=
  Holds (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- Check a bounded interval of the fixed point orbit directly in the kernel.
private theorem roots2at16128 : Covers (rootTest rowData radii 2) 16128 16384 :=
  Holds (by decide +kernel)

theorem roots2 : Covers (rootTest rowData radii 2) 0 16384 :=
  (Covers.join 8192
    (Covers.join 4096
    (Covers.join 2048
    (Covers.join 1024
    (Covers.join 512
    (Covers.join 256 roots2at0 roots2at256)
    (Covers.join 768 roots2at512 roots2at768))
    (Covers.join 1536
    (Covers.join 1280 roots2at1024 roots2at1280)
    (Covers.join 1792 roots2at1536 roots2at1792)))
    (Covers.join 3072
    (Covers.join 2560
    (Covers.join 2304 roots2at2048 roots2at2304)
    (Covers.join 2816 roots2at2560 roots2at2816))
    (Covers.join 3584
    (Covers.join 3328 roots2at3072 roots2at3328)
    (Covers.join 3840 roots2at3584 roots2at3840))))
    (Covers.join 6144
    (Covers.join 5120
    (Covers.join 4608
    (Covers.join 4352 roots2at4096 roots2at4352)
    (Covers.join 4864 roots2at4608 roots2at4864))
    (Covers.join 5632
    (Covers.join 5376 roots2at5120 roots2at5376)
    (Covers.join 5888 roots2at5632 roots2at5888)))
    (Covers.join 7168
    (Covers.join 6656
    (Covers.join 6400 roots2at6144 roots2at6400)
    (Covers.join 6912 roots2at6656 roots2at6912))
    (Covers.join 7680
    (Covers.join 7424 roots2at7168 roots2at7424)
    (Covers.join 7936 roots2at7680 roots2at7936)))))
    (Covers.join 12288
    (Covers.join 10240
    (Covers.join 9216
    (Covers.join 8704
    (Covers.join 8448 roots2at8192 roots2at8448)
    (Covers.join 8960 roots2at8704 roots2at8960))
    (Covers.join 9728
    (Covers.join 9472 roots2at9216 roots2at9472)
    (Covers.join 9984 roots2at9728 roots2at9984)))
    (Covers.join 11264
    (Covers.join 10752
    (Covers.join 10496 roots2at10240 roots2at10496)
    (Covers.join 11008 roots2at10752 roots2at11008))
    (Covers.join 11776
    (Covers.join 11520 roots2at11264 roots2at11520)
    (Covers.join 12032 roots2at11776 roots2at12032))))
    (Covers.join 14336
    (Covers.join 13312
    (Covers.join 12800
    (Covers.join 12544 roots2at12288 roots2at12544)
    (Covers.join 13056 roots2at12800 roots2at13056))
    (Covers.join 13824
    (Covers.join 13568 roots2at13312 roots2at13568)
    (Covers.join 14080 roots2at13824 roots2at14080)))
    (Covers.join 15360
    (Covers.join 14848
    (Covers.join 14592 roots2at14336 roots2at14592)
    (Covers.join 15104 roots2at14848 roots2at15104))
    (Covers.join 15872
    (Covers.join 15616 roots2at15360 roots2at15616)
    (Covers.join 16128 roots2at15872 roots2at16128))))))

end CollatzLocal.Narrow.Orbit.Caps
end
