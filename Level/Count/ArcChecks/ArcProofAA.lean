module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece298 : Region 25 9 0x257f2c00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0xab),
    (11, 0x73b7),
    (13, 0x52f169e77),
    (16, 0x4f22de77),
    (17, 0x1dc7b7),
    (18, 0x1cf19ecf),
    (19, 0x171bb7),
    (20, 0x3cbb7),
    (21, 0x1f27b7),
    (22, 0xf0fb7),
    (24, 0x5727b7),
    (26, 0x4f2bb7),
    (29, 0x4f17b7)])
  decide +kernel

theorem sweepPiece527 : Region 10 6 0xbff003e0 := by
  apply accepted_sound (j := 2) (xs := [
    (5, 0xab),
    (6, 0xab),
    (7, 0xab),
    (8, 0x2db),
    (9, 0x757),
    (20, 0x173c397b2f),
    (21, 0x4f1bb7),
    (22, 0xf3b7),
    (23, 0x3c7b7),
    (24, 0x73b7),
    (25, 0xab),
    (26, 0x73b7),
    (27, 0xab),
    (28, 0x73b7),
    (29, 0x73b7),
    (31, 0x73b7)])
  decide +kernel

theorem sweepPiece291 : Region 24 9 0x257f0c00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0xab),
    (11, 0x73b7),
    (16, 0x4f22de77),
    (17, 0x1dc7b7),
    (18, 0x1cf19ecf),
    (19, 0x13c3bb7),
    (20, 0x3cbb7),
    (21, 0x7c8fb7),
    (22, 0xf0fb7),
    (24, 0x5727b7),
    (26, 0x4f2bb7),
    (29, 0x4f17b7)])
  decide +kernel

theorem sweepPiece532 : Region 11 6 0xbff803e0 := by
  apply accepted_sound (j := 2) (xs := [
    (5, 0xab),
    (6, 0xab),
    (7, 0xab),
    (8, 0xab),
    (9, 0xab),
    (19, 0x373b7),
    (20, 0xdcbb7),
    (21, 0x1cbb7),
    (22, 0xab),
    (23, 0x73b7),
    (24, 0xab),
    (25, 0xab),
    (26, 0xab),
    (27, 0xab),
    (28, 0xab),
    (29, 0xab),
    (31, 0xab)])
  decide +kernel

theorem sweepPiece191 : Region 26 10 0x1294e000 := by
  apply accepted_sound (j := 5) (xs := [
    (13, 0x2f3b7),
    (14, 0x3c5ecf),
    (15, 0x1717b7),
    (18, 0x71bb7),
    (20, 0x1f27b7),
    (23, 0x15c7b7),
    (25, 0x12f2bb7),
    (28, 0x4f17b7)])
  decide +kernel

theorem sweepPiece192 : Region 27 10 0x1294e000 := by
  apply accepted_sound (j := 5) (xs := [
    (13, 0x2f3b7),
    (14, 0x3c5ecf),
    (15, 0x1717b7),
    (18, 0x71bb7),
    (20, 0x1f27b7),
    (23, 0x15c7b7),
    (25, 0x4f2bb7),
    (28, 0x4f17b7)])
  decide +kernel

theorem sweepPiece449 : Region 14 7 0xafc0700 := by
  apply accepted_sound (j := 3) (xs := [
    (8, 0xab),
    (9, 0xab),
    (10, 0xab),
    (18, 0xdc7b7),
    (19, 0x1dc67b7),
    (20, 0x71bb7),
    (21, 0x73b7),
    (22, 0xf3b7),
    (23, 0x73b7),
    (25, 0x73b7),
    (27, 0x73b7)])
  decide +kernel

theorem sweepPiece456 : Region 15 7 0xafc0f00 := by
  apply accepted_sound (j := 3) (xs := [
    (8, 0xab),
    (9, 0xab),
    (10, 0xab),
    (11, 0x73b7),
    (18, 0x173b7),
    (19, 0x3727b7),
    (20, 0x1cbb7),
    (21, 0xab),
    (22, 0xf3b7),
    (23, 0x9db),
    (25, 0x1db7),
    (27, 0x73b7)])
  decide +kernel

theorem sweepPiece395 : Region 20 8 0x2fe0600 := by
  apply accepted_sound (j := 3) (xs := [
    (9, 0xab),
    (10, 0x9db),
    (17, 0x32f22de77),
    (18, 0x1dc7b7),
    (19, 0x1cf19ecf),
    (20, 0x4f1bb7),
    (21, 0xf3b7),
    (22, 0x7c7b7),
    (23, 0x1c7b7),
    (25, 0x5cbb7)])
  decide +kernel

theorem sweepPiece402 : Region 21 8 0x2fe0600 := by
  apply accepted_sound (j := 3) (xs := [
    (9, 0xab),
    (10, 0x9db),
    (17, 0xcbc8de77),
    (18, 0x1dc7b7),
    (19, 0x3719ecf),
    (20, 0x4f1bb7),
    (21, 0xf3b7),
    (22, 0x3c7b7),
    (23, 0x1c7b7),
    (25, 0x173b7)])
  decide +kernel

theorem sweepPiece577 : Region 11 5 0x3fe2ff4 := by
  apply accepted_sound (j := 1) (xs := [
    (2, 0x1),
    (4, 0xab),
    (5, 0x1),
    (6, 0xab),
    (7, 0x1),
    (8, 0x1),
    (9, 0x1),
    (10, 0x1),
    (11, 0xab),
    (13, 0xab),
    (17, 0xf3b7),
    (18, 0x3c7b7),
    (19, 0xab),
    (20, 0x1),
    (21, 0xab),
    (22, 0x1),
    (23, 0x1),
    (24, 0x1),
    (25, 0x1)])
  decide +kernel

theorem sweepPiece306 : Region 26 9 0x2fac00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0x757),
    (11, 0x73b7),
    (13, 0x52f169e77),
    (15, 0x46f237b1f),
    (16, 0x13c8b7b7),
    (17, 0x1dc7b7),
    (18, 0x7719ecf),
    (19, 0x171bb7),
    (21, 0x1f27b7)])
  decide +kernel

theorem sweepPiece574 : Region 10 5 0x3f807a4 := by
  apply accepted_sound (j := 1) (xs := [
    (2, 0x1),
    (5, 0x1),
    (7, 0xab),
    (8, 0x1),
    (9, 0xab),
    (10, 0xab),
    (19, 0x5c7b7),
    (20, 0xab),
    (21, 0x9db),
    (22, 0xab),
    (23, 0x1),
    (24, 0x1),
    (25, 0x1)])
  decide +kernel

theorem sweepPiece313 : Region 27 9 0x2fac00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0x757),
    (11, 0x73b7),
    (13, 0x4f169e77),
    (15, 0x11bc8decf),
    (16, 0x13c8b7b7),
    (17, 0xdc7b7),
    (18, 0x7719ecf),
    (19, 0x171bb7),
    (21, 0x1f27b7)])
  decide +kernel

theorem sweepPiece505 : Region 17 7 0x7f0f00 := by
  apply accepted_sound (j := 2) (xs := [
    (8, 0xab),
    (9, 0xab),
    (10, 0xab),
    (11, 0x9db),
    (16, 0x46f29ecf),
    (17, 0x46f2379cf),
    (18, 0x5c7b7),
    (19, 0x173b7),
    (20, 0x5cbb7),
    (21, 0x73b7),
    (22, 0x757)])
  decide +kernel

theorem sweepPiece548 : Region 12 6 0xbe0ff0 := by
  apply accepted_sound (j := 2) (xs := [
    (4, 0x1),
    (5, 0xab),
    (6, 0x1),
    (7, 0xab),
    (8, 0xab),
    (9, 0xab),
    (10, 0xab),
    (11, 0xab),
    (17, 0x11bca5ecf),
    (18, 0x1c7b7),
    (19, 0x757),
    (20, 0x73b7),
    (21, 0xab),
    (23, 0xab)])
  decide +kernel

theorem sweepPiece582 : Region 12 5 0x17e1ff4 := by
  apply accepted_sound (j := 1) (xs := [
    (2, 0x1),
    (4, 0x357),
    (5, 0x1),
    (6, 0x1),
    (7, 0x1),
    (8, 0xab),
    (9, 0x1),
    (10, 0x1),
    (11, 0x1),
    (12, 0xab),
    (17, 0x2f3b7),
    (18, 0xbc7b7),
    (19, 0xab),
    (20, 0x1),
    (21, 0x1),
    (22, 0x1),
    (24, 0x1)])
  decide +kernel

theorem sweepPiece323 : Region 28 9 0x2fac00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0x757),
    (11, 0x1db7),
    (13, 0x4f169e77),
    (15, 0x11bc8decf),
    (16, 0x4f0b7b7),
    (17, 0xdc7b7),
    (18, 0x1dc67b7),
    (19, 0x171bb7),
    (21, 0x1f27b7)])
  decide +kernel

theorem sweepPiece492 : Region 16 7 0x7d0f00 := by
  apply accepted_sound (j := 2) (xs := [
    (8, 0xab),
    (9, 0xab),
    (10, 0xab),
    (11, 0x9db),
    (16, 0x116f1a5ecf),
    (18, 0x33c5e77),
    (19, 0x173b7),
    (20, 0x171bb7),
    (21, 0x3cbb7),
    (22, 0x73b7)])
  decide +kernel

theorem sweepPiece585 : Region 13 5 0x17e1ff4 := by
  apply accepted_sound (j := 1) (xs := [
    (2, 0x1),
    (4, 0xab),
    (5, 0x1),
    (6, 0x1),
    (7, 0x1),
    (8, 0x1),
    (9, 0x1),
    (10, 0x1),
    (11, 0x1),
    (12, 0xab),
    (17, 0x73b7),
    (18, 0x1c7b7),
    (19, 0xab),
    (20, 0x1),
    (21, 0x1),
    (22, 0x1),
    (24, 0x1)])
  decide +kernel

theorem sweepPiece330 : Region 29 9 0x2fac00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0xab),
    (11, 0x1db7),
    (13, 0x13c569e77),
    (15, 0x11bc8decf),
    (16, 0xf0b7b7),
    (17, 0x173b7),
    (18, 0x3727b7),
    (19, 0x71bb7),
    (21, 0x1f3b7)])
  decide +kernel

theorem sweepPiece338 : Region 30 9 0x2fa800 := by
  apply accepted_sound (j := 4) (xs := [
    (11, 0x1db7),
    (13, 0x13c569e77),
    (15, 0x46f25ecf),
    (16, 0xf0b7b7),
    (17, 0x173b7),
    (18, 0x3727b7),
    (19, 0x71bb7),
    (21, 0xf3b7)])
  decide +kernel

theorem sweepPiece518 : Region 19 7 0x3fbe00 := by
  apply accepted_sound (j := 2) (xs := [
    (9, 0xab),
    (10, 0xab),
    (11, 0xab),
    (12, 0xab),
    (13, 0x5cbb7),
    (15, 0xbcae77),
    (16, 0x2f3b7),
    (17, 0xbc97b7),
    (18, 0x173b7),
    (19, 0x757),
    (20, 0x73b7),
    (21, 0x73b7)])
  decide +kernel

theorem sweepPiece555 : Region 14 6 0x3fefb1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b),
    (4, 0x1),
    (5, 0xab),
    (7, 0xab),
    (8, 0x1),
    (9, 0xab),
    (10, 0xab),
    (11, 0xab),
    (13, 0x757),
    (14, 0x1cbb7),
    (15, 0x1c6bb7),
    (16, 0x73b7),
    (17, 0x1c7b7),
    (18, 0x9db),
    (19, 0xab),
    (20, 0xab),
    (21, 0x1)])
  decide +kernel

theorem sweepPiece222 : Region 33 10 0x17b800 := by
  apply accepted_sound (j := 4) (xs := [
    (11, 0x1cbb7),
    (12, 0x1c6bb7),
    (13, 0x6f2e77),
    (15, 0x4bc8de71f),
    (16, 0xdc5e77),
    (17, 0x3727b7),
    (18, 0xcf0e7b2f),
    (20, 0x7cbb7)])
  decide +kernel

theorem sweepPiece221 : Region 32 10 0x17b800 := by
  apply accepted_sound (j := 4) (xs := [
    (11, 0x1cbb7),
    (12, 0x72bb7),
    (13, 0x1bcbb7),
    (15, 0x4bc8de71f),
    (16, 0x3717977),
    (17, 0x3727b7),
    (18, 0xcf0e7b2f),
    (20, 0x7cbb7)])
  decide +kernel

theorem sweepPiece566 : Region 16 6 0x3ffff1 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0xb3b),
    (4, 0xab),
    (5, 0x1),
    (6, 0x1),
    (7, 0x1),
    (8, 0x1),
    (9, 0xab),
    (10, 0x1),
    (11, 0x1),
    (12, 0xab),
    (13, 0xab),
    (14, 0x9db),
    (15, 0x1cbb7),
    (16, 0x3cbb7),
    (17, 0x73b7),
    (18, 0x73b7),
    (19, 0xab),
    (20, 0xab),
    (21, 0xab)])
  decide +kernel

theorem sweepPiece513 : Region 18 7 0x3f0e00 := by
  apply accepted_sound (j := 2) (xs := [
    (9, 0xab),
    (10, 0xab),
    (11, 0x9db),
    (16, 0x6f27b7),
    (17, 0x11bc8decf),
    (18, 0x5c7b7),
    (19, 0x73b7),
    (20, 0x5cbb7),
    (21, 0x73b7)])
  decide +kernel

theorem sweepPiece438 : Region 25 8 0x1f4c01 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x155d977),
    (10, 0xab),
    (11, 0x1db7),
    (14, 0x14bc69e77),
    (16, 0x6f25ecf),
    (17, 0x717b7),
    (18, 0x173b7),
    (19, 0x5cbb7),
    (20, 0x73b7)])
  decide +kernel

theorem sweepPiece341 : Region 31 9 0x2f8800 := by
  apply accepted_sound (j := 4) (xs := [
    (11, 0x1db7),
    (15, 0x11bc8decf),
    (16, 0x3c37b7),
    (17, 0x173b7),
    (18, 0x3727b7),
    (19, 0x1cbb7),
    (21, 0xf3b7)])
  decide +kernel

theorem sweepPiece417 : Region 23 8 0x1f0c01 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x155d977),
    (10, 0x9db),
    (11, 0x1db7),
    (16, 0x11bc8decf),
    (17, 0x13c37b7),
    (18, 0x173b7),
    (19, 0xdcbb7),
    (20, 0x1cbb7)])
  decide +kernel

theorem sweepPiece567 : Region 17 6 0x3ffff1 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0xb3b),
    (4, 0xab),
    (5, 0x1),
    (6, 0x1),
    (7, 0x1),
    (8, 0x1),
    (9, 0x1),
    (10, 0x1),
    (11, 0x1),
    (12, 0x1),
    (13, 0xab),
    (14, 0xab),
    (15, 0xab),
    (16, 0x73b7),
    (17, 0xab),
    (18, 0x9db),
    (19, 0xab),
    (20, 0x1),
    (21, 0xab)])
  decide +kernel

theorem sweepPiece410 : Region 22 8 0x1f0401 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x155d977),
    (10, 0x9db),
    (16, 0x46f28decf),
    (17, 0x13c37b7),
    (18, 0x373b7),
    (19, 0x371bb7),
    (20, 0x1cbb7)])
  decide +kernel

theorem sweepPiece435 : Region 24 8 0x1f0c01 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x155d977),
    (10, 0xab),
    (11, 0x1db7),
    (16, 0x11bc8decf),
    (17, 0x4f17b7),
    (18, 0x173b7),
    (19, 0x5cbb7),
    (20, 0x1cbb7)])
  decide +kernel

theorem sweepPiece442 : Region 26 8 0xfc401 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x155d977),
    (10, 0xab),
    (14, 0x14f1ae77),
    (15, 0x6f3b7),
    (16, 0x2f25ecf),
    (17, 0x717b7),
    (18, 0x73b7),
    (19, 0x5cbb7)])
  decide +kernel

theorem sweepPiece197 : Region 28 10 0x16a800 := by
  apply accepted_sound (j := 5) (xs := [
    (11, 0x73b7),
    (13, 0x2f3b7),
    (15, 0x717b7),
    (17, 0x371bb7),
    (18, 0x71bb7),
    (20, 0x1f27b7)])
  decide +kernel

theorem sweepPiece198 : Region 29 10 0x16a800 := by
  apply accepted_sound (j := 5) (xs := [
    (11, 0x73b7),
    (13, 0x2f3b7),
    (15, 0x717b7),
    (17, 0xdcbb7),
    (18, 0x71bb7),
    (20, 0x1f27b7)])
  decide +kernel

theorem sweepPiece200 : Region 30 10 0x16a800 := by
  apply accepted_sound (j := 5) (xs := [
    (11, 0x73b7),
    (13, 0x2f3b7),
    (15, 0x717b7),
    (17, 0xdcbb7),
    (18, 0x71bb7),
    (20, 0x1f27b7)])
  decide +kernel

theorem sweepPiece201 : Region 31 10 0x16a800 := by
  apply accepted_sound (j := 5) (xs := [
    (11, 0x73b7),
    (13, 0x2f3b7),
    (15, 0x717b7),
    (17, 0x3727b7),
    (18, 0x71bb7),
    (20, 0x7cbb7)])
  decide +kernel

theorem sweepPiece370 : Region 35 9 0xf8800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x1db7),
    (15, 0x11bc9ecf),
    (16, 0x46f2379cf),
    (17, 0x33c5e77),
    (18, 0x373b7),
    (19, 0xdc67b7)])
  decide +kernel

theorem sweepPiece528 : Region 20 7 0xffc00 := by
  apply accepted_sound (j := 2) (xs := [
    (10, 0xab),
    (11, 0xab),
    (12, 0xab),
    (13, 0x173b7),
    (14, 0x1c6bb7),
    (15, 0x3cae77),
    (16, 0xf3b7),
    (17, 0x3c7b7),
    (18, 0x73b7),
    (19, 0x757)])
  decide +kernel

theorem sweepPiece531 : Region 21 7 0xffc01 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b),
    (10, 0xab),
    (11, 0xab),
    (12, 0xab),
    (13, 0x757),
    (14, 0x1cbb7),
    (15, 0x3cbb7),
    (16, 0xf3b7),
    (17, 0x3c7b7),
    (18, 0x73b7),
    (19, 0xab)])
  decide +kernel

theorem sweepPiece445 : Region 27 8 0xfc400 := by
  apply accepted_sound (j := 3) (xs := [
    (10, 0xab),
    (14, 0x13c6bb7),
    (15, 0x6f3b7),
    (16, 0xbc5ecf),
    (17, 0x1c7b7),
    (18, 0x73b7),
    (19, 0x5cbb7)])
  decide +kernel

theorem sweepPiece233 : Region 36 10 0x6f000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7),
    (13, 0x1bcae77),
    (14, 0x6f27b7),
    (15, 0x4bc8de71f),
    (17, 0x3727b7),
    (18, 0x33c67b2f)])
  decide +kernel

theorem sweepPiece234 : Region 37 10 0x6f000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7),
    (13, 0x1bcae77),
    (14, 0x6f27b7),
    (15, 0x12f237b1f),
    (17, 0xdc7b7),
    (18, 0xcf19ecf)])
  decide +kernel

theorem sweepPiece228 : Region 35 10 0x6b800 := by
  apply accepted_sound (j := 4) (xs := [
    (11, 0x1cbb7),
    (12, 0x1c6bb7),
    (13, 0x6f2e77),
    (15, 0x4bc8de71f),
    (17, 0x3727b7),
    (18, 0x33c67b2f)])
  decide +kernel

theorem sweepPiece367 : Region 34 9 0xe8800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x1db7),
    (15, 0x11bc9ecf),
    (17, 0x33c5e77),
    (18, 0x373b7),
    (19, 0x3719ecf)])
  decide +kernel

theorem sweepPiece6 : Region 0 8 0xff800 := by
  apply accepted_sound (j := 8) (xs := [
    (11, 0xdb7),
    (12, 0xab),
    (13, 0xab),
    (14, 0xdb7),
    (15, 0xdb7),
    (16, 0xdb7),
    (17, 0xf2ecf),
    (18, 0x73b7),
    (19, 0x73b7)])
  decide +kernel

theorem sweepPiece360 : Region 32 9 0xe8000 := by
  apply accepted_sound (j := 3) (xs := [
    (15, 0x46f25ecf),
    (17, 0x33c8de77),
    (18, 0x3727b7),
    (19, 0xcf19ecf)])
  decide +kernel

theorem sweepPiece363 : Region 33 9 0xe8000 := by
  apply accepted_sound (j := 3) (xs := [
    (15, 0x46f25ecf),
    (17, 0x33c5e77),
    (18, 0x3727b7),
    (19, 0xcf19ecf)])
  decide +kernel

theorem sweepPiece380 : Region 37 9 0x5d800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x757),
    (12, 0x1c6bb7),
    (14, 0x46f1ae77),
    (15, 0x6f27b7),
    (16, 0x11bc8decf),
    (18, 0x373b7)])
  decide +kernel

theorem sweepPiece533 : Region 22 7 0x7fc01 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b),
    (10, 0xab),
    (11, 0xab),
    (12, 0xab),
    (13, 0xab),
    (14, 0x1cbb7),
    (15, 0xf3b7),
    (16, 0x73b7),
    (17, 0x1c7b7),
    (18, 0x73b7)])
  decide +kernel

theorem sweepPiece225 : Region 34 10 0x63800 := by
  apply accepted_sound (j := 4) (xs := [
    (11, 0x1cbb7),
    (12, 0x1c6bb7),
    (13, 0x6f2e77),
    (17, 0x3727b7),
    (18, 0xcf0e7b2f)])
  decide +kernel

theorem sweepPiece589 : Region 14 5 0xffffc := by
  apply accepted_sound (j := 1) (xs := [
    (2, 0xab),
    (3, 0x351f),
    (4, 0x1),
    (5, 0x1),
    (6, 0x1),
    (7, 0x1),
    (8, 0x1),
    (9, 0x1),
    (10, 0x1),
    (11, 0x1),
    (12, 0x1),
    (13, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0xab),
    (17, 0x1),
    (18, 0x1),
    (19, 0x1)])
  decide +kernel

theorem sweepPiece534 : Region 23 7 0x7fc01 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b),
    (10, 0xab),
    (11, 0xab),
    (12, 0xab),
    (13, 0xab),
    (14, 0x9db),
    (15, 0xf3b7),
    (16, 0x757),
    (17, 0x73b7),
    (18, 0xab)])
  decide +kernel

theorem sweepPiece592 : Region 15 5 0xffffc := by
  apply accepted_sound (j := 1) (xs := [
    (2, 0xab),
    (3, 0xd45f),
    (4, 0x1),
    (5, 0x1),
    (6, 0x0),
    (7, 0x0),
    (8, 0x0),
    (9, 0x0),
    (10, 0x1),
    (11, 0x1),
    (12, 0x1),
    (13, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0x1),
    (17, 0x1),
    (18, 0x1),
    (19, 0x1)])
  decide +kernel

theorem sweepPiece236 : Region 38 10 0x2f000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7),
    (13, 0x1bcae77),
    (14, 0x6f27b7),
    (15, 0x12f237b1f),
    (17, 0xdc7b7)])
  decide +kernel

theorem sweepPiece377 : Region 36 9 0x58800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x757),
    (15, 0x6f27b7),
    (16, 0x11bc8decf),
    (18, 0x373b7)])
  decide +kernel

theorem sweepPiece453 : Region 29 8 0x3f800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x757),
    (12, 0x757),
    (13, 0x1cbb7),
    (14, 0x1c6bb7),
    (15, 0x2f3b7),
    (16, 0x3c7b7),
    (17, 0x1c7b7)])
  decide +kernel

theorem sweepPiece569 : Region 18 6 0x7f841 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0xb3b),
    (6, 0x1),
    (11, 0x1),
    (12, 0x1),
    (13, 0x1),
    (14, 0xab),
    (15, 0xab),
    (16, 0x73b7),
    (17, 0xab),
    (18, 0x9db)])
  decide +kernel

theorem sweepPiece237 : Region 39 10 0x2e000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0x1bcae77),
    (14, 0x6f27b7),
    (15, 0x12f237b1f),
    (17, 0xdc7b7)])
  decide +kernel

theorem sweepPiece248 : Region 40 10 0x2e000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0x1bcae77),
    (14, 0x6f27b7),
    (15, 0x11bc8decf),
    (17, 0x373b7)])
  decide +kernel

theorem sweepPiece251 : Region 41 10 0x2e000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0x1bcae77),
    (14, 0x6f27b7),
    (15, 0x11bc8decf),
    (17, 0x373b7)])
  decide +kernel

theorem sweepPiece255 : Region 42 10 0x2e000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0x1bcae77),
    (14, 0x6f27b7),
    (15, 0x4bc8decf),
    (17, 0x373b7)])
  decide +kernel

theorem sweepPiece457 : Region 30 8 0x3f000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x757),
    (13, 0x1cbb7),
    (14, 0x1c6bb7),
    (15, 0xf3b7),
    (16, 0x3c7b7),
    (17, 0x73b7)])
  decide +kernel

theorem sweepPiece258 : Region 43 10 0x2e000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0x1bcae77),
    (14, 0x1bcbb7),
    (15, 0x4bc8decf),
    (17, 0x373b7)])
  decide +kernel

theorem sweepPiece411 : Region 44 9 0xd800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0xab),
    (12, 0x73b7),
    (14, 0xbcae77),
    (15, 0x6f3b7)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
