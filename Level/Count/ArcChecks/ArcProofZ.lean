module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece195 : Region 14 9 0x1bfffe95000 := by
  apply accepted_sound (j := 5) (xs := [
    (12, 0x3c6bb7),
    (14, 0x46f237b1f),
    (16, 0x1dc7b7),
    (19, 0x7cbb7),
    (21, 0xf0fb7),
    (22, 0x5c7b7),
    (23, 0x35727b7),
    (24, 0x172bb7),
    (25, 0x4bc5a9e77),
    (26, 0x4bcbb7),
    (27, 0x3c7b7),
    (28, 0xcbc8b5e77),
    (29, 0x33c7b7),
    (30, 0x5cbb7),
    (31, 0x33c2d9e77),
    (32, 0x11f1bb7),
    (33, 0x42df18f9cf),
    (34, 0x47c8f9cf),
    (35, 0x53c7b7),
    (36, 0x34f28f9cf),
    (37, 0x53ca7b7),
    (39, 0x4bca79cf),
    (40, 0x4bc979cf)])
  decide +kernel

theorem sweepPiece491 : Region 8 6 0x49ffff8000e0 := by
  apply accepted_sound (j := 2) (xs := [
    (5, 0x1),
    (6, 0xab),
    (7, 0xab),
    (23, 0x42fc61fb1f),
    (24, 0x4f0fb7),
    (25, 0x173b7),
    (26, 0x15ca7b7),
    (27, 0x1cbb7),
    (28, 0x12f2bb7),
    (29, 0x3c7b7),
    (30, 0x73b7),
    (31, 0x13c7b7),
    (32, 0x173b7),
    (33, 0x73b7),
    (34, 0x3cbb7),
    (35, 0x73b7),
    (36, 0xf27b7),
    (37, 0x1c7b7),
    (38, 0x73b7),
    (39, 0x173b7),
    (40, 0x13cbb7),
    (43, 0x73b7),
    (46, 0x73b7)])
  decide +kernel

theorem sweepPiece254 : Region 21 9 0x9057ffd0c00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0xab),
    (11, 0x73b7),
    (16, 0xcf22de77),
    (18, 0x1cf0e7b2f),
    (19, 0x13c3bb7),
    (20, 0x7cbb7),
    (21, 0x43f23ecf),
    (22, 0x4f0fb7),
    (23, 0x5c7b7),
    (24, 0x15ca7b7),
    (25, 0x172bb7),
    (26, 0x4bca9e77),
    (27, 0x2f27b7),
    (28, 0x3c7b7),
    (29, 0x33c97b7),
    (30, 0xdc7b7),
    (32, 0x47c67b7),
    (34, 0x45f23ecf),
    (40, 0x46f2979cf),
    (43, 0xcf1979cf)])
  decide +kernel

theorem sweepPiece512 : Region 9 6 0x49ffffc001e0 := by
  apply accepted_sound (j := 2) (xs := [
    (5, 0xab),
    (6, 0xab),
    (7, 0xab),
    (8, 0x2db),
    (22, 0x7cbb7),
    (23, 0x43f23ecf),
    (24, 0x1c7b7),
    (25, 0x73b7),
    (26, 0x5cbb7),
    (27, 0x73b7),
    (28, 0x3cbb7),
    (29, 0x73b7),
    (30, 0x33b7),
    (31, 0x73b7),
    (32, 0x73b7),
    (33, 0x2db),
    (34, 0x73b7),
    (35, 0x73b7),
    (36, 0x73b7),
    (37, 0x73b7),
    (38, 0x357),
    (39, 0x73b7),
    (40, 0x73b7),
    (43, 0x73b7),
    (46, 0xdb7)])
  decide +kernel

theorem sweepPiece128 : Region 14 10 0x480bcb400000 := by
  apply accepted_sound (j := 6) (xs := [
    (22, 0x5c7b7),
    (24, 0x4f2bb7),
    (25, 0x3cbb7),
    (27, 0x4f17b7),
    (30, 0x13c67b7),
    (31, 0x47cbb7),
    (32, 0x42df18f9cf),
    (33, 0x47c8f9cf),
    (35, 0x14f28f9cf),
    (43, 0x1c7c39e72f),
    (46, 0x51f23e71f)])
  decide +kernel

theorem sweepPiece223 : Region 17 9 0x1ffff94000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x116f25ecf),
    (16, 0x1cf237977),
    (19, 0x47c39e77),
    (20, 0xfcbb7),
    (21, 0x43f21fb1f),
    (22, 0x53c1fb7),
    (23, 0x15c7b7),
    (24, 0x54f29ecf),
    (25, 0x4f2bb7),
    (26, 0x12bca9e3cf),
    (27, 0x4af25ecf),
    (28, 0x3c97b7),
    (29, 0x33c8d79cf),
    (30, 0x2cf19ecf),
    (31, 0x5c67b7),
    (32, 0x31f0b679cf),
    (33, 0x11f19ecf),
    (34, 0x142df262f8f1f),
    (35, 0x51f22f9cf),
    (36, 0x53c8fb7)])
  decide +kernel

theorem sweepPiece219 : Region 16 9 0x1fffe84000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x45bc8decf),
    (19, 0x47c2e78f7),
    (21, 0x43f21fb1f),
    (22, 0x53c87e77),
    (23, 0x15c7b7),
    (24, 0x54f29ecf),
    (25, 0x4f2a7b7),
    (26, 0x116bca9e3cf),
    (27, 0x4af25ecf),
    (28, 0x13c97b7),
    (29, 0xb3c8b5e5cf),
    (30, 0x5b3c65ecf),
    (31, 0x33c67b7),
    (32, 0xc7c2b679cf),
    (33, 0x45f18f9cf),
    (34, 0x50b7c986f8f1f),
    (35, 0x147ca16f9cf),
    (36, 0x14f23e77)])
  decide +kernel

theorem sweepPiece129 : Region 15 10 0x480bcb400000 := by
  apply accepted_sound (j := 6) (xs := [
    (22, 0x5c7b7),
    (24, 0x4f2bb7),
    (25, 0x3cbb7),
    (27, 0x4f17b7),
    (30, 0x13c67b7),
    (31, 0x3cbb7),
    (32, 0x45f18f9cf),
    (33, 0x11f23ecf),
    (35, 0x14f28f9cf),
    (43, 0x1c7c39e72f),
    (46, 0x11f23e71f)])
  decide +kernel

theorem sweepPiece322 : Region 14 8 0x90f7fd00200 := by
  apply accepted_sound (j := 4) (xs := [
    (9, 0xab),
    (20, 0x7cbb7),
    (22, 0xf0fb7),
    (23, 0x5c7b7),
    (24, 0x5727b7),
    (25, 0x5cbb7),
    (26, 0x4bca7b7),
    (27, 0xbcbb7),
    (28, 0xf3b7),
    (29, 0x4f17b7),
    (30, 0x5c7b7),
    (32, 0x4f1bb7),
    (33, 0x3cbb7),
    (34, 0x47c8fb7),
    (35, 0x3c8fb7),
    (40, 0x12f29e77),
    (43, 0xcf27b7)])
  decide +kernel

theorem sweepPiece337 : Region 15 8 0x90f7fd00600 := by
  apply accepted_sound (j := 4) (xs := [
    (9, 0xab),
    (10, 0x73b7),
    (20, 0x3cbb7),
    (22, 0xf0fb7),
    (23, 0x73b7),
    (24, 0x15c7b7),
    (25, 0x5cbb7),
    (26, 0x4f2bb7),
    (27, 0x3cbb7),
    (28, 0x73b7),
    (29, 0xf17b7),
    (30, 0x5c7b7),
    (32, 0x171bb7),
    (33, 0x73b7),
    (34, 0x11f27b7),
    (35, 0x3c7b7),
    (40, 0x12f27b7),
    (43, 0x5c7b7)])
  decide +kernel

theorem sweepPiece190 : Region 13 9 0x10400000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (46, 0x11f23ecf),
    (52, 0x4bca5e3cf)])
  decide +kernel

theorem sweepPiece149 : Region 16 10 0x10000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (52, 0x132af2a5e4bc9f)])
  decide +kernel

theorem sweepPiece151 : Region 17 10 0x10000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (52, 0x4caf2a5e4bc9f)])
  decide +kernel

theorem sweepPiece186 : Region 12 9 0x10000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (52, 0x14af2a5e3c9f)])
  decide +kernel

theorem sweepPiece220 : Region 16 9 0x496000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (37, 0x5d2f28f972f),
    (38, 0x14bca79cf),
    (40, 0xc2aef198de2f1f),
    (43, 0xbc7c637972f),
    (46, 0x10fc63e3cf)])
  decide +kernel

theorem sweepPiece224 : Region 17 9 0x496000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (37, 0x74bca3e72f),
    (38, 0x14bca79cf),
    (40, 0x30aef1a378f1f),
    (43, 0x1cf197972f),
    (46, 0x11f18f9cf)])
  decide +kernel

theorem sweepPiece269 : Region 23 9 0x1012f7f0c00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0xab),
    (11, 0x173b7),
    (16, 0x4f22de77),
    (17, 0x1dc7b7),
    (18, 0x1cf19ecf),
    (19, 0x13c3bb7),
    (20, 0x7cbb7),
    (21, 0x7c8fb7),
    (22, 0xf0fb7),
    (24, 0x5727b7),
    (25, 0x5cbb7),
    (26, 0x12f2bb7),
    (27, 0xbcbb7),
    (29, 0x4f17b7),
    (32, 0x13c67b7),
    (40, 0x12f2979cf)])
  decide +kernel

theorem sweepPiece262 : Region 22 9 0x1012f7d0c00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0xab),
    (11, 0x173b7),
    (16, 0xcf22de77),
    (18, 0x73c67b2f),
    (19, 0x13c3bb7),
    (20, 0x7cbb7),
    (21, 0x1f23ecf),
    (22, 0xf0fb7),
    (24, 0x5727b7),
    (25, 0x172bb7),
    (26, 0x4bca7b7),
    (27, 0x2f27b7),
    (29, 0x33c97b7),
    (32, 0x13c67b7),
    (40, 0x12f2979cf)])
  decide +kernel

theorem sweepPiece78 : Region 6 10 0x92da4000000 := by
  apply accepted_sound (j := 7) (xs := [
    (26, 0x3c7b7),
    (29, 0x13c6ecf),
    (31, 0x47c8f9cf),
    (32, 0x13c8f9cf),
    (34, 0x14f28f9cf),
    (35, 0x4f2b9cf),
    (37, 0x4bca79cf),
    (40, 0xcf18de5cf),
    (43, 0x11f19e3cf)])
  decide +kernel

theorem sweepPiece171 : Region 22 10 0x102b6b56000 := by
  apply accepted_sound (j := 5) (xs := [
    (13, 0xf3b7),
    (14, 0x3c5ecf),
    (16, 0x373b7),
    (18, 0xf1bb7),
    (20, 0x7c8fb7),
    (21, 0xf0fb7),
    (23, 0x5727b7),
    (25, 0x12f29e77),
    (26, 0x2f27b7),
    (28, 0xcf25e77),
    (29, 0x33c7b7),
    (31, 0x11f19e77),
    (33, 0x42df18f9cf),
    (40, 0x4bc979cf)])
  decide +kernel

theorem sweepPiece172 : Region 23 10 0x102b6b56000 := by
  apply accepted_sound (j := 5) (xs := [
    (13, 0x2f3b7),
    (14, 0x3c5ecf),
    (16, 0x373b7),
    (18, 0x71bb7),
    (20, 0x1f27b7),
    (21, 0xf0fb7),
    (23, 0x5727b7),
    (25, 0x4bcae77),
    (26, 0xbcbb7),
    (28, 0xcf25e77),
    (29, 0xdc7b7),
    (31, 0x11f19e77),
    (33, 0x10df18f9cf),
    (40, 0x4bc979cf)])
  decide +kernel

theorem sweepPiece79 : Region 7 10 0x92da4000000 := by
  apply accepted_sound (j := 7) (xs := [
    (26, 0x3c7b7),
    (29, 0x171bb7),
    (31, 0x47c8f9cf),
    (32, 0x13c8f9cf),
    (34, 0x14f28f9cf),
    (35, 0x172bb7),
    (37, 0x12f279cf),
    (40, 0xcf25e5cf),
    (43, 0x47c679cf)])
  decide +kernel

theorem sweepPiece167 : Region 20 10 0x102b7a24000 := by
  apply accepted_sound (j := 5) (xs := [
    (14, 0xf17b7),
    (17, 0xdc6ecf),
    (21, 0xf0fb7),
    (23, 0x5727b7),
    (24, 0x172bb7),
    (25, 0x12f29e77),
    (26, 0x2f27b7),
    (28, 0x33c95e77),
    (29, 0xcf27b7),
    (31, 0x11f1679cf),
    (33, 0x50b7c63e71f),
    (40, 0xcbc8de71f)])
  decide +kernel

theorem sweepPiece168 : Region 21 10 0x102b7a24000 := by
  apply accepted_sound (j := 5) (xs := [
    (14, 0xf17b7),
    (17, 0xdc6ecf),
    (21, 0xf0fb7),
    (23, 0x5727b7),
    (24, 0x172bb7),
    (25, 0x12f29e77),
    (26, 0x2f27b7),
    (28, 0xcf25e77),
    (29, 0xcf27b7),
    (31, 0x11f19e77),
    (33, 0x142df18f9cf),
    (40, 0xcbc979cf)])
  decide +kernel

theorem sweepPiece187 : Region 24 10 0x10096b46000 := by
  apply accepted_sound (j := 5) (xs := [
    (13, 0x2f3b7),
    (14, 0x3c5ecf),
    (18, 0x71bb7),
    (20, 0x1f27b7),
    (21, 0xf0fb7),
    (23, 0x5727b7),
    (25, 0x12f2bb7),
    (26, 0xbcbb7),
    (28, 0x33c97b7),
    (31, 0x11f19e77),
    (40, 0x4bc979cf)])
  decide +kernel

theorem sweepPiece565 : Region 8 5 0x97fffc0000c := by
  apply accepted_sound (j := 1) (xs := [
    (2, 0x1),
    (3, 0xab),
    (22, 0x3cbb7),
    (23, 0x757),
    (24, 0x73b7),
    (25, 0xab),
    (26, 0xab),
    (27, 0xab),
    (28, 0xab),
    (29, 0xab),
    (30, 0xab),
    (31, 0x1),
    (32, 0xab),
    (33, 0x1),
    (34, 0x1),
    (35, 0xab),
    (36, 0x1),
    (37, 0xab),
    (38, 0xab),
    (40, 0xab),
    (43, 0xab)])
  decide +kernel

theorem sweepPiece188 : Region 25 10 0x10096b46000 := by
  apply accepted_sound (j := 5) (xs := [
    (13, 0x2f3b7),
    (14, 0x3c5ecf),
    (18, 0x71bb7),
    (20, 0x1f27b7),
    (21, 0xf0fb7),
    (23, 0x5727b7),
    (25, 0x12f2bb7),
    (26, 0xbcbb7),
    (28, 0x33c97b7),
    (31, 0x13c67b7),
    (40, 0x4bc979cf)])
  decide +kernel

theorem sweepPiece359 : Region 16 8 0xafff00600 := by
  apply accepted_sound (j := 3) (xs := [
    (9, 0xab),
    (10, 0x73b7),
    (20, 0x11f0b9e77),
    (21, 0x3f27b7),
    (22, 0x43f21fb1f),
    (23, 0x14f0fb7),
    (24, 0x15c7b7),
    (25, 0x53ca7b7),
    (26, 0x4f2bb7),
    (27, 0x12f29e77),
    (28, 0x2f27b7),
    (29, 0x3c7b7),
    (30, 0x33c97b7),
    (31, 0x3727b7),
    (33, 0x47c67b7),
    (35, 0x11f23ecf)])
  decide +kernel

theorem sweepPiece366 : Region 17 8 0xafff00600 := by
  apply accepted_sound (j := 3) (xs := [
    (9, 0xab),
    (10, 0x9db),
    (20, 0x47c39e77),
    (21, 0x7cbb7),
    (22, 0x43f23ecf),
    (23, 0x4f0fb7),
    (24, 0x5c7b7),
    (25, 0x15ca7b7),
    (26, 0x5cbb7),
    (27, 0x4bca7b7),
    (28, 0x2f27b7),
    (29, 0x3c7b7),
    (30, 0xcf17b7),
    (31, 0x1727b7),
    (33, 0x4f1bb7),
    (35, 0x11f23ecf)])
  decide +kernel

theorem sweepPiece196 : Region 14 9 0x80000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (43, 0xcf19ecf)])
  decide +kernel

theorem sweepPiece434 : Region 12 7 0xaffe00300 := by
  apply accepted_sound (j := 3) (xs := [
    (8, 0xab),
    (9, 0x357),
    (21, 0x7cbb7),
    (22, 0x43f18fb7),
    (23, 0xf0fb7),
    (24, 0x73b7),
    (25, 0x5727b7),
    (26, 0x1cbb7),
    (27, 0x4f2bb7),
    (28, 0xf3b7),
    (29, 0x73b7),
    (30, 0x1c7b7),
    (31, 0x73b7),
    (33, 0x1cbb7),
    (35, 0x3c7b7)])
  decide +kernel

theorem sweepPiece441 : Region 13 7 0xafff00300 := by
  apply accepted_sound (j := 3) (xs := [
    (8, 0xab),
    (9, 0x357),
    (20, 0x5c3bb7),
    (21, 0xf3b7),
    (22, 0x1f27b7),
    (23, 0x1c7b7),
    (24, 0x73b7),
    (25, 0x173b7),
    (26, 0x73b7),
    (27, 0x1cbb7),
    (28, 0x73b7),
    (29, 0x33b7),
    (30, 0x73b7),
    (31, 0x73b7),
    (33, 0x73b7),
    (35, 0x73b7)])
  decide +kernel

theorem sweepPiece376 : Region 18 8 0x5ffa0600 := by
  apply accepted_sound (j := 3) (xs := [
    (9, 0xab),
    (10, 0x9db),
    (17, 0x1cbc8b7977),
    (19, 0x1cf0e7b2f),
    (20, 0x47c3bb7),
    (21, 0x7cbb7),
    (22, 0x1f23ecf),
    (23, 0x4f0fb7),
    (24, 0x173b7),
    (25, 0x5727b7),
    (26, 0x1cbb7),
    (27, 0x12f2bb7),
    (28, 0x3c7b7),
    (30, 0x4f17b7)])
  decide +kernel

theorem sweepPiece383 : Region 19 8 0x5ffe0600 := by
  apply accepted_sound (j := 3) (xs := [
    (9, 0xab),
    (10, 0x9db),
    (17, 0x32f22de77),
    (18, 0x1dc7b7),
    (19, 0x73c39ecf),
    (20, 0x4f1bb7),
    (21, 0xf3b7),
    (22, 0x7c8fb7),
    (23, 0x1c7b7),
    (24, 0x73b7),
    (25, 0x5cbb7),
    (26, 0x1cbb7),
    (27, 0x3cbb7),
    (28, 0xf3b7),
    (30, 0x5c7b7)])
  decide +kernel

theorem sweepPiece551 : Region 13 6 0xbf8ff1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b),
    (4, 0x1),
    (5, 0xab),
    (6, 0x1),
    (7, 0xab),
    (8, 0xab),
    (9, 0xab),
    (10, 0xab),
    (11, 0xab),
    (15, 0xd3c569e77),
    (16, 0x6f3b7),
    (17, 0xbc7b7),
    (18, 0x73b7),
    (19, 0xab),
    (20, 0x73b7),
    (21, 0xab),
    (23, 0xab)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
