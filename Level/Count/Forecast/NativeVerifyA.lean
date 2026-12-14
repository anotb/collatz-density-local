module

public import Level.Count.Data.NativeData

/-! Independent 512-cell checks for the two static tilted profiles. -/

@[expose] public section
namespace CollatzLocal.Narrow.NativeGrid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA1 : Checked 512 1024 :=
  checked_rows 512 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA2 : Checked 1024 1536 :=
  checked_rows 1024 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA3 : Checked 1536 2048 :=
  checked_rows 1536 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA4 : Checked 2048 2560 :=
  checked_rows 2048 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA5 : Checked 2560 3072 :=
  checked_rows 2560 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA6 : Checked 3072 3584 :=
  checked_rows 3072 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA7 : Checked 3584 4096 :=
  checked_rows 3584 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA8 : Checked 4096 4608 :=
  checked_rows 4096 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA9 : Checked 4608 5120 :=
  checked_rows 4608 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA10 : Checked 5120 5632 :=
  checked_rows 5120 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA11 : Checked 5632 6144 :=
  checked_rows 5632 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA12 : Checked 6144 6656 :=
  checked_rows 6144 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA13 : Checked 6656 7168 :=
  checked_rows 6656 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA14 : Checked 7168 7680 :=
  checked_rows 7168 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA15 : Checked 7680 8192 :=
  checked_rows 7680 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA16 : Checked 8192 8704 :=
  checked_rows 8192 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA17 : Checked 8704 9216 :=
  checked_rows 8704 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA18 : Checked 9216 9728 :=
  checked_rows 9216 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA19 : Checked 9728 10240 :=
  checked_rows 9728 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA20 : Checked 10240 10752 :=
  checked_rows 10240 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA21 : Checked 10752 11264 :=
  checked_rows 10752 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA22 : Checked 11264 11776 :=
  checked_rows 11264 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA23 : Checked 11776 12288 :=
  checked_rows 11776 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA24 : Checked 12288 12800 :=
  checked_rows 12288 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA25 : Checked 12800 13312 :=
  checked_rows 12800 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA26 : Checked 13312 13824 :=
  checked_rows 13312 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA27 : Checked 13824 14336 :=
  checked_rows 13824 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA28 : Checked 14336 14848 :=
  checked_rows 14336 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA29 : Checked 14848 15360 :=
  checked_rows 14848 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA30 : Checked 15360 15872 :=
  checked_rows 15360 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA31 : Checked 15872 16384 :=
  checked_rows 15872 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA32 : Checked 16384 16896 :=
  checked_rows 16384 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA33 : Checked 16896 17408 :=
  checked_rows 16896 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA34 : Checked 17408 17920 :=
  checked_rows 17408 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA35 : Checked 17920 18432 :=
  checked_rows 17920 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA36 : Checked 18432 18944 :=
  checked_rows 18432 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsA37 : Checked 18944 19456 :=
  checked_rows 18944 512 (by decide +kernel)

theorem partA : Checked 0 19456 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join checked_start
    cellsA1)
    (Checked.join cellsA2
    cellsA3))
    (Checked.join (Checked.join cellsA4
    cellsA5)
    (Checked.join cellsA6
    (Checked.join cellsA7
    cellsA8))))
    (Checked.join (Checked.join (Checked.join cellsA9
    cellsA10)
    (Checked.join cellsA11
    (Checked.join cellsA12
    cellsA13)))
    (Checked.join (Checked.join cellsA14
    cellsA15)
    (Checked.join cellsA16
    (Checked.join cellsA17
    cellsA18)))))
    (Checked.join (Checked.join (Checked.join (Checked.join cellsA19
    cellsA20)
    (Checked.join cellsA21
    cellsA22))
    (Checked.join (Checked.join cellsA23
    cellsA24)
    (Checked.join cellsA25
    (Checked.join cellsA26
    cellsA27))))
    (Checked.join (Checked.join (Checked.join cellsA28
    cellsA29)
    (Checked.join cellsA30
    (Checked.join cellsA31
    cellsA32)))
    (Checked.join (Checked.join cellsA33
    cellsA34)
    (Checked.join cellsA35
    (Checked.join cellsA36
    cellsA37))))))

end CollatzLocal.Narrow.NativeGrid
end
