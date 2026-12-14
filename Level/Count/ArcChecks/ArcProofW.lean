module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece320 : Region 7 7 0x48001249249240f080000101 := by
  apply accepted_sound (j := 4) (xs := [
    (0, 0x55d977),
    (8, 0xab),
    (31, 0x33c67b7),
    (36, 0x53c8fb7),
    (37, 0x5d2f28be5cf),
    (38, 0x53ca7b7),
    (39, 0x3cbb7),
    (46, 0x47c679cf),
    (49, 0x53c8f9cf),
    (52, 0x13c9e77),
    (55, 0x13c7b7),
    (58, 0x1cbb7),
    (61, 0x73b7),
    (64, 0x53ca79cf),
    (67, 0x12f279cf),
    (70, 0x4f279cf),
    (73, 0x4f279cf),
    (76, 0x4f279cf),
    (91, 0x4c9f264f93c9f),
    (94, 0x4c9f264f93c9f)])
  decide +kernel

theorem sweepPiece121 : Region 6 9 0x12000012000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (73, 0x5323f2647e4c7c63f),
    (76, 0x1327ca64f949f263f),
    (97, 0x4c72393f264e327e4c7193f18e327f),
    (100, 0x1323c993f2639327e4c7263f2638c7f)])
  decide +kernel

theorem sweepPiece288 : Region 6 7 0x480012492492008000000101 := by
  apply accepted_sound (j := 4) (xs := [
    (0, 0x15d977),
    (8, 0xab),
    (39, 0x12f29e77),
    (49, 0x147c87e5cf),
    (52, 0x14bca79cf),
    (55, 0x33c979cf),
    (58, 0x13c679cf),
    (61, 0x4f279cf),
    (64, 0x52f28f93c9f),
    (67, 0x12f29793c9f),
    (70, 0xcf19793c9f),
    (73, 0x11f18f93c9f),
    (76, 0x53c8f93c9f),
    (91, 0x4c9f264f9327c993f),
    (94, 0x4c9f264f9327c993f)])
  decide +kernel

theorem sweepPiece535 : Region 3 4 0x492092400000000000000004 := by
  apply accepted_sound (j := 2) (xs := [
    (2, 0x1),
    (70, 0x11c67c98cf92f25f),
    (73, 0x4727c8e4f93c9f),
    (76, 0x4c9f264f93c9f),
    (79, 0x4c9f264f93c9f),
    (85, 0x149ca4fca4e51f9327c993f),
    (88, 0x52ca5f29652f9327c993f),
    (91, 0x32ca5f19652f9327c993f),
    (94, 0x32c65f19632f9327c993f)])
  decide +kernel

theorem sweepPiece216 : Region 8 8 0x480002490092008000000400 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0x1db7),
    (39, 0x4bca79cf),
    (49, 0x151f282abf95c9f),
    (52, 0x14bca978f2f),
    (55, 0x32f25e5cf),
    (64, 0x349f1a4f94f29f),
    (67, 0x131bca3792f25f),
    (70, 0x1c9f19793c9f),
    (73, 0x4c7c64f93c9f),
    (91, 0xcb197c65932f9327c993f),
    (94, 0xc7197c64e32f9327c993f)])
  decide +kernel

theorem sweepPiece138 : Region 4 8 0x480012400000000000000400 := by
  apply accepted_sound (j := 5) (xs := [
    (10, 0x33b7),
    (70, 0x4718fc8e33e327c65f),
    (73, 0x14723f2391f931f193f),
    (76, 0x14c9f2991f949f263f),
    (91, 0x10f27238cfc878ce4c6f8cb265f1964cbf),
    (94, 0x11c8f21e4fc8e4e43c67e327193f1938cbf)])
  decide +kernel

theorem sweepPiece483 : Region 4 5 0x92492492492000000000018 := by
  apply accepted_sound (j := 2) (xs := [
    (3, 0x1),
    (4, 0xab),
    (49, 0x10fc8f9cf),
    (52, 0x53ca79cf),
    (55, 0x132bca978bc9f),
    (58, 0x2cf197972f),
    (61, 0x47c63e3cf),
    (64, 0x53c8f9cf),
    (67, 0x4bca79cf),
    (70, 0x13c979cf),
    (73, 0x4f279cf),
    (76, 0x4f279cf),
    (79, 0x4f279cf),
    (82, 0x4cbca4f93c9f),
    (85, 0x327c99793c9f),
    (88, 0x1327c64f93c9f),
    (91, 0x4c9f264f93c9f)])
  decide +kernel

theorem sweepPiece229 : Region 9 8 0x8000249009240f000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (36, 0xd3ca2f9cf),
    (37, 0x5574bc692f972f),
    (38, 0xd2f0ba79cf),
    (39, 0x12f29e77),
    (46, 0x10fc155e3e3cf),
    (49, 0x14f287e5cf),
    (52, 0x4bca79cf),
    (55, 0x33c979cf),
    (64, 0x52f28f93c9f),
    (67, 0x32f29793c9f),
    (70, 0xc9f19793c9f),
    (73, 0x31f18f93c9f),
    (91, 0x33197c664f9327c993f)])
  decide +kernel

theorem sweepPiece420 : Region 3 5 0x92480490000000000000010 := by
  apply accepted_sound (j := 3) (xs := [
    (4, 0x1),
    (64, 0xd27c662f94f23f),
    (67, 0x4c6f1a4f93c9f),
    (70, 0xcbc99793c9f),
    (79, 0x14728fca391f9327c993f),
    (82, 0x14b28fca651f9327c993f),
    (85, 0x14b297ca594f9327c993f),
    (88, 0xcb297c9652f9327c993f),
    (91, 0x32c97c6592f9327c993f)])
  decide +kernel

theorem sweepPiece16 : Region 0 10 0x92480000000000000000000 := by
  apply accepted_sound (j := 10) (xs := [
    (79, 0x4c9f264f9327c993f),
    (82, 0x4c9f264f9327c993f),
    (85, 0x1327265f264e4c9f9327265f2659327f),
    (88, 0x4c9c993f264e4c9f8c9c993f264e4cbf),
    (91, 0x1327264fc9939327e4c9c993f1939327f)])
  decide +kernel

theorem sweepPiece92 : Region 4 9 0x92490000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (76, 0x51ca3f0e8e51f9327c993f),
    (79, 0x52ca3f28e51f9327c993f),
    (82, 0x52ca5f29651f9327c993f),
    (85, 0x132ca5f29652f9327c993f),
    (88, 0x32c997c99652f9327c993f),
    (91, 0x327197c65932f9327c993f)])
  decide +kernel

theorem sweepPiece153 : Region 9 9 0x12480092482000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (49, 0x14f28f9cf),
    (55, 0x2c9f18ab578cf25f),
    (58, 0x317c58f91f19f),
    (61, 0x147c98be4f23f),
    (64, 0x14bca4f93c9f),
    (67, 0x32f29793c9f),
    (79, 0x5328fca651f9327c993f),
    (82, 0x52ca7ca594f9327c993f),
    (85, 0x4b297c9652f9327c993f),
    (88, 0x32c97c6592f9327c993f)])
  decide +kernel

theorem sweepPiece521 : Region 5 5 0x1249249249249ff40000018 := by
  apply accepted_sound (j := 2) (xs := [
    (3, 0x1),
    (4, 0x2db),
    (30, 0x4bc97b7),
    (32, 0xb3c97b7),
    (33, 0x5cbb7),
    (34, 0x31f167b7),
    (35, 0x47cbb7),
    (36, 0x117c63ecf),
    (37, 0x47c8fb7),
    (38, 0x73b7),
    (39, 0x53ca7b7),
    (40, 0xd2f1a79cf),
    (43, 0x13c97b7),
    (46, 0x73b7),
    (49, 0x73b7),
    (52, 0x73b7),
    (55, 0xf3b7),
    (58, 0x73b7),
    (61, 0x73b7),
    (64, 0x73b7),
    (67, 0x73b7),
    (70, 0x73b7),
    (73, 0x73b7),
    (76, 0x73b7),
    (79, 0x73b7),
    (82, 0x13c79cf),
    (85, 0x13cb9cf),
    (88, 0x13c79cf)])
  decide +kernel

theorem sweepPiece112 : Region 3 8 0x12480092000000000000c00 := by
  apply accepted_sound (j := 6) (xs := [
    (10, 0xdb7),
    (11, 0x3cbb7),
    (61, 0xcc9f262f94f23f),
    (64, 0x1319f1a4f92f29f),
    (67, 0x11cbc98de4f25f),
    (79, 0x149c98fca3931f94c9f2653f),
    (82, 0x14b293f293947e4ca7c993f),
    (85, 0x4cb297ca5949f9327c993f),
    (88, 0x132c997c99652f9327c993f)])
  decide +kernel

theorem sweepPiece211 : Region 4 7 0x12490002400000000000300 := by
  apply accepted_sound (j := 4) (xs := [
    (8, 0xab),
    (9, 0x73b7),
    (58, 0x2c5f0aab593e4f19f),
    (61, 0xd17c98be4f23f),
    (76, 0x51c8fca391f9327c993f),
    (79, 0x5328fca651f9327c993f),
    (82, 0x14b29f29651f9327c993f),
    (85, 0x12ca5f29652f9327c993f),
    (88, 0x32c97c9652f9327c993f)])
  decide +kernel

theorem sweepPiece104 : Region 5 9 0x12492400000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (70, 0x4718fc8e33e327c993f),
    (73, 0x14723f2391f9327c993f),
    (76, 0x14ca3f2991f9327c993f),
    (79, 0x52ca7ca651f9327c993f),
    (82, 0x12ca7ca594f9327c993f),
    (85, 0x12c97c9652f9327c993f),
    (88, 0x32c97c6592f9327c993f)])
  decide +kernel

theorem sweepPiece69 : Region 3 9 0x49240d25bfc0000 := by
  apply accepted_sound (j := 7) (xs := [
    (18, 0xf3b7),
    (19, 0x73b7),
    (20, 0x1db7),
    (21, 0x5c7b7),
    (22, 0x73b7),
    (23, 0x4bcae77),
    (24, 0xbcbb7),
    (25, 0xf3b7),
    (27, 0xcf25e77),
    (28, 0x5c67b7),
    (30, 0x117c679cf),
    (33, 0x53c8f9cf),
    (36, 0x4bca79cf),
    (38, 0x4bc979cf),
    (39, 0x4f179cf),
    (46, 0x547ca0aafe4f23f),
    (49, 0x14bca9e4f29f),
    (52, 0xcbc9793c9f),
    (55, 0x33c6793c9f),
    (58, 0x47c8f93c9f)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
