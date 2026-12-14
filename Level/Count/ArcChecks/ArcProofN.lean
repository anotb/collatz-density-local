module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece142 : Region 4 8 0x402000000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (133, 0x2cb2657259632bf165932b92cb2657e3319719632fc6632e32c97f),
    (142, 0x12c972593c964b92ca7f2592e4b2792c9c9653f9325c593c96392c9fc98b92c9e2c9c964ff)])
  decide +kernel

theorem sweepPiece392 : Region 5 6 0x402490000000000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (124, 0x327193f1938c9f9327c993f),
    (127, 0x4c9f264f9327c993f),
    (130, 0x4c9c993f264e4c9f931c98fc98e327f),
    (133, 0x1327264fc9939327e4c9c98fc98e4c7f),
    (142, 0x132ca5f29652f9327c993f)])
  decide +kernel

theorem sweepPiece177 : Region 3 7 0x402000000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (133, 0x2cb2657259632bf1658cae4cb295f8cc65c6592fc6632e32c97f),
    (142, 0x4b25c964f259392ca7f2592e4b2792c9c9653f9317193c6392c9fc638b278c9c964ff)])
  decide +kernel

theorem sweepPiece485 : Region 4 5 0x402492000000000000000000000000000000 := by
  apply accepted_sound (j := 2) (xs := [
    (121, 0x13197c9632f9327c993f),
    (124, 0xc9c64fc64e32f9327c993f),
    (127, 0x131c64fc638c9f9327c993f),
    (130, 0x4c9f264f9327c993f),
    (133, 0x4c9f264f9327c993f),
    (142, 0x4cb297ca5949f9327c993f)])
  decide +kernel

theorem sweepPiece47 : Region 1 8 0x40000000000000000000000000000003f800 := by
  apply accepted_sound (j := 7) (xs := [
    (11, 0xdb7),
    (12, 0x3c7b7),
    (13, 0x1c7b7),
    (14, 0x1db7),
    (15, 0x371b9cf),
    (16, 0x171bb7),
    (17, 0x7cbb7),
    (142, 0x12c972593c964b92ca7f2592e4b29e4b25c9653f9325c964f2592e4b27f2592e4b2792c9c964ff)])
  decide +kernel

theorem sweepPiece163 : Region 5 8 0x402000000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (133, 0x331971992fc6632e32c97e3319c664fc664e3327f),
    (142, 0xc5c593c58e4b2fc638b278b1c965f8c719c638cfc638ce31c67f)])
  decide +kernel

theorem sweepPiece203 : Region 2 6 0x4000000000000000000000000000000000c1 := by
  apply accepted_sound (j := 4) (xs := [
    (0, 0x155d977),
    (6, 0x1),
    (7, 0xab),
    (142, 0x4b29723653c9652e51b29fc9652e46ca792ca728d94fe4b25c964f2592e4b29fc964b92c9e4b272594ff)])
  decide +kernel

theorem sweepPiece14 : Region 0 9 0x400000000000000000000000000000000000 := by
  apply accepted_sound (j := 9) (xs := [
    (142, 0x4b2972594bc964b92ca7f2592e4b29792ca5ca3653f92c972592f2592e4b29fc964b92ca792c972594ff)])
  decide +kernel

theorem sweepPiece88 : Region 2 8 0x400000000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (142, 0x12c972593c964b92ca7f2592e4b29e4b25c9653f9325c964f2592e4b27f2592e4b2792c9c964ff)])
  decide +kernel

theorem sweepPiece41 : Region 1 9 0x400000000000000000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (142, 0x4b25c964f2592e4b29fc964b92c9e4b25c9653f9325c964f264b92c9fc992e4b2792c9c964ff)])
  decide +kernel

theorem sweepPiece571 : Region 5 4 0x249249249249249249249249fffc000002 := by
  apply accepted_sound (j := 1) (xs := [
    (1, 0x1),
    (26, 0x73b7),
    (27, 0x5727b7),
    (28, 0x73b7),
    (29, 0x3cbb7),
    (30, 0x73b7),
    (31, 0xab),
    (32, 0x73b7),
    (33, 0xab),
    (34, 0xab),
    (35, 0xdb7),
    (36, 0xab),
    (37, 0x73b7),
    (38, 0xab),
    (39, 0xab),
    (40, 0x173b7),
    (43, 0x73b7),
    (46, 0xab),
    (49, 0xab),
    (52, 0xab),
    (55, 0xab),
    (58, 0xab),
    (61, 0x1),
    (64, 0x1),
    (67, 0xab),
    (70, 0xab),
    (73, 0xab),
    (76, 0xab),
    (79, 0xab),
    (82, 0xab),
    (85, 0xab),
    (88, 0xab),
    (91, 0xab),
    (94, 0xdb7),
    (97, 0xdb7),
    (100, 0xdb7),
    (103, 0xdb7),
    (106, 0xdb7),
    (109, 0xdb7),
    (112, 0xdb7),
    (115, 0x73b7),
    (118, 0x73b7),
    (121, 0x739cf),
    (124, 0x739cf),
    (127, 0x4f279cf),
    (130, 0x739cf),
    (133, 0x739cf)])
  decide +kernel

theorem sweepPiece160 : Region 5 8 0x12400000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (106, 0x527263f293931f94b27c993f),
    (109, 0x54ca9ca9947f2a654795321fe4ca72993f2994e5327f),
    (112, 0x14b2a72a6547f2995395328fe4ca72653f265394ca7f)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
