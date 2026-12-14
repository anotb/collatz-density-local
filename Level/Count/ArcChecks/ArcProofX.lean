module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece182 : Region 6 8 0x2480492482000000000600 := by
  apply accepted_sound (j := 5) (xs := [
    (9, 0xab),
    (10, 0x73b7),
    (49, 0x14f28f9cf),
    (55, 0x2c9f18aab578cf25f),
    (58, 0x317c593e4f19f),
    (61, 0x147c98be4f23f),
    (64, 0x52f28f93c9f),
    (67, 0x32f29793c9f),
    (70, 0x31f19793c9f),
    (79, 0x14ca7ca651f9327c993f),
    (82, 0x12ca7ca594f9327c993f),
    (85, 0x12ca5f2594f9327c993f)])
  decide +kernel

theorem sweepPiece193 : Region 7 8 0x2480492492404000000600 := by
  apply accepted_sound (j := 5) (xs := [
    (9, 0xab),
    (10, 0x1db7),
    (38, 0x4bca7b7),
    (46, 0x11f18f9cf),
    (49, 0x53c8f9cf),
    (52, 0x14af156a9792f29f),
    (55, 0x2cbc65793c9f),
    (58, 0x31f16793c9f),
    (61, 0x51f23e4f1f),
    (64, 0x52f29e4f2f),
    (67, 0x4bc97971f),
    (70, 0x33c678f2f),
    (79, 0x4ca7c993e52f23f),
    (82, 0x4c9f264f8cf29f),
    (85, 0x4c9f264f91f25f)])
  decide +kernel

theorem sweepPiece240 : Region 5 7 0x2492492480000000000300 := by
  apply accepted_sound (j := 4) (xs := [
    (8, 0xab),
    (9, 0x33b7),
    (55, 0x32f257971f),
    (58, 0xc7c678f2f),
    (61, 0x147c8f9cf),
    (64, 0x156cc9f1992f94f29f),
    (67, 0x1319f198cf92f25f),
    (70, 0x11c9f2393e33c9f),
    (73, 0x1323f264f93c9f),
    (76, 0x4c9f264f93c9f),
    (79, 0x4c9f264f93c9f),
    (82, 0x4c9f264f93c9f),
    (85, 0x4c9f264f93c9f)])
  decide +kernel

theorem sweepPiece145 : Region 8 9 0x12480092000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (61, 0xd1f262f94f23f),
    (64, 0x51bc693e4f29f),
    (67, 0x32f263793c9f),
    (79, 0x52ca3f28e51f9327c993f),
    (82, 0x52ca5f29651f9327c993f),
    (85, 0x32ca5f29652f9327c993f),
    (88, 0x32ca5f19652f9327c993f)])
  decide +kernel

theorem sweepPiece352 : Region 4 6 0x24924920000000000000c0 := by
  apply accepted_sound (j := 3) (xs := [
    (6, 0xab),
    (7, 0xab),
    (61, 0x4c5f18be47c9f),
    (64, 0x349f28f93c9f),
    (67, 0x52f29793c9f),
    (70, 0x32f19793c9f),
    (73, 0x4718fc856e31f8c9f193f),
    (76, 0x14723f2391f931f263f),
    (79, 0x14ca3f2991f949f293f),
    (82, 0x14b29f2994f932f293f),
    (85, 0x12ca7c9653e327c993f)])
  decide +kernel

theorem sweepPiece158 : Region 5 8 0x2412492000000000000400 := by
  apply accepted_sound (j := 5) (xs := [
    (10, 0x33b7),
    (61, 0xcc97c9856be51f23f),
    (64, 0x3319f1a4f94f29f),
    (67, 0x132f2633e4f25f),
    (70, 0x327c8e4f93c9f),
    (73, 0x4c9f264f93c9f),
    (76, 0x4c9f264f93c9f),
    (82, 0x149ca4fca4e51f9327c993f),
    (85, 0x132ca4fca5949f9327c993f)])
  decide +kernel

theorem sweepPiece33 : Region 1 9 0x2002492000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (61, 0xcc65f1992f949f263f),
    (64, 0xc719f198cf932f293f),
    (67, 0x11c9f2393e4c9f265f),
    (70, 0x4c8fc991f9327c993f),
    (73, 0x4c9f264f9327c993f),
    (85, 0x11c6719873f26338cc39f932c993f2659327f)])
  decide +kernel

theorem sweepPiece15 : Region 0 10 0x12492492490100000000 := by
  apply accepted_sound (j := 10) (xs := [
    (32, 0xdb7),
    (40, 0x739cf),
    (43, 0x1cb9cf),
    (46, 0x4f279cf),
    (49, 0x4f279cf),
    (52, 0x4f279cf),
    (55, 0x13c9e5cf),
    (58, 0x4c9f264f91f263f),
    (61, 0x1327c993e51f23f),
    (64, 0x1327c993e52f263f),
    (67, 0x1327c993e4c9f293f),
    (70, 0x4c9f264f9327c993f),
    (73, 0x4c9f264f9327c993f),
    (76, 0x4c9f264f9327c993f)])
  decide +kernel

theorem sweepPiece25 : Region 1 10 0x12492492490100000000 := by
  apply accepted_sound (j := 9) (xs := [
    (32, 0x1cecf),
    (40, 0xcf19e4f2f),
    (43, 0x11f23e4f1f),
    (46, 0x53c9e72f),
    (49, 0x13c9e71f),
    (52, 0x13c9e72f),
    (55, 0x4f278f1f),
    (58, 0x4f27972f),
    (61, 0x13c9e3c9f),
    (64, 0x4f2793c9f),
    (67, 0x1327c993e49f265f),
    (70, 0x1327c993e4cf193f),
    (73, 0x1327c993e327c993f),
    (76, 0x4c9f264f9327c993f)])
  decide +kernel

theorem sweepPiece547 : Region 6 5 0x40009249249ffff400008 := by
  apply accepted_sound (j := 2) (xs := [
    (3, 0x1),
    (22, 0xfc3bb7),
    (24, 0xf0fb7),
    (25, 0x73b7),
    (26, 0x173b7),
    (27, 0x73b7),
    (28, 0x3cbb7),
    (29, 0x73b7),
    (30, 0xab),
    (31, 0x73b7),
    (32, 0x1db7),
    (33, 0xab),
    (34, 0x73b7),
    (35, 0xab),
    (36, 0x73b7),
    (37, 0x33b7),
    (38, 0xab),
    (39, 0x73b7),
    (40, 0x73b7),
    (43, 0xdb7),
    (46, 0xab),
    (49, 0xab),
    (52, 0xab),
    (55, 0xdb7),
    (58, 0xdb7),
    (61, 0xdb7),
    (64, 0xab),
    (67, 0xab),
    (82, 0xdb7)])
  decide +kernel

theorem sweepPiece554 : Region 7 5 0x40009249249ffffc00048 := by
  apply accepted_sound (j := 2) (xs := [
    (3, 0x1),
    (6, 0xab),
    (22, 0xf3b7),
    (23, 0x1f27b7),
    (24, 0x73b7),
    (25, 0xab),
    (26, 0x1db7),
    (27, 0xab),
    (28, 0x73b7),
    (29, 0xab),
    (30, 0xab),
    (31, 0xab),
    (32, 0xab),
    (33, 0x1),
    (34, 0xab),
    (35, 0xab),
    (36, 0xab),
    (37, 0xab),
    (38, 0x1),
    (39, 0xab),
    (40, 0xab),
    (43, 0xab),
    (46, 0x1),
    (49, 0x1),
    (52, 0x1),
    (55, 0xab),
    (58, 0xab),
    (61, 0xab),
    (64, 0xab),
    (67, 0xab),
    (82, 0xab)])
  decide +kernel

theorem sweepPiece433 : Region 6 6 0x1200249249f5000000e0 := by
  apply accepted_sound (j := 3) (xs := [
    (5, 0x1),
    (6, 0xab),
    (7, 0x9db),
    (32, 0xdc67b7),
    (34, 0x47c67b7),
    (36, 0x45f22f9cf),
    (37, 0x13c7b7),
    (38, 0x14f28f9cf),
    (39, 0x5ca7b7),
    (40, 0x4bca7b7),
    (43, 0x5c7b7),
    (46, 0xc7c679cf),
    (49, 0x47c8f9cf),
    (52, 0x4f27b7),
    (55, 0x3c7b7),
    (58, 0x73b7),
    (61, 0x73b7),
    (73, 0x4f279cf),
    (76, 0x4f279cf)])
  decide +kernel

theorem sweepPiece54 : Region 2 9 0x40049200d013fc0000 := by
  apply accepted_sound (j := 7) (xs := [
    (18, 0xf3b7),
    (19, 0x73b7),
    (20, 0xdb7),
    (21, 0x5c7b7),
    (22, 0x73b7),
    (23, 0x4bca79cf),
    (24, 0x4bc979cf),
    (25, 0xf17b7),
    (28, 0x33c679cf),
    (36, 0x12f29e3cf),
    (38, 0xc2abbc8de3c5f),
    (39, 0x33c979cf),
    (49, 0x152bc55aa4f92f29f),
    (52, 0xb2f265792f25f),
    (55, 0x31f165e4f19f),
    (58, 0x51f18f93c9f),
    (70, 0x4718fc8e31f9327c993f)])
  decide +kernel

theorem sweepPiece120 : Region 6 9 0x40049200a024bff000 := by
  apply accepted_sound (j := 6) (xs := [
    (12, 0x1db7),
    (13, 0xf17b7),
    (14, 0x1c7b7),
    (15, 0x173b7),
    (16, 0x371bb7),
    (17, 0x71bb7),
    (18, 0xf3b7),
    (19, 0x7c8fb7),
    (20, 0xf0fb7),
    (21, 0x1c7b7),
    (23, 0x172bb7),
    (26, 0x3c97b7),
    (29, 0x3719ecf),
    (37, 0x4bca79cf),
    (39, 0x4bc979cf),
    (49, 0xab54bca8f94f29f),
    (52, 0xcaf295e4bc9f),
    (55, 0x2cf19793c9f),
    (58, 0x11f18f93c9f),
    (70, 0x4723f2393e327c65f)])
  decide +kernel

theorem sweepPiece166 : Region 10 9 0x80000492000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (49, 0x53ca79cf),
    (52, 0x131abc55aa5e4bc9f),
    (55, 0xb2f195e33c9f),
    (58, 0x317c58f93c9f),
    (79, 0x4ca7ca653e4c9f293f)])
  decide +kernel

theorem sweepPiece103 : Region 5 9 0x9249000a024bfe000 := by
  apply accepted_sound (j := 6) (xs := [
    (13, 0x3c7b7),
    (14, 0x5c7b7),
    (15, 0x173b7),
    (16, 0x171bb7),
    (17, 0x1cbb7),
    (18, 0xf3b7),
    (19, 0x7c8fb7),
    (20, 0xf0fb7),
    (21, 0x5c7b7),
    (23, 0x172bb7),
    (26, 0x2f25ecf),
    (29, 0xcf19ecf),
    (37, 0x4bca79cf),
    (39, 0x31bc8de71f),
    (52, 0xc55abca5792f25f),
    (55, 0x2c9f165e33c9f),
    (58, 0x317c63e47c9f),
    (61, 0x51f28f93c9f),
    (64, 0x52f29793c9f),
    (67, 0x32f19793c9f)])
  decide +kernel

theorem sweepPiece91 : Region 4 9 0x9248000a000ffe000 := by
  apply accepted_sound (j := 6) (xs := [
    (13, 0x1c7b7),
    (14, 0x5c7b7),
    (15, 0x173b7),
    (16, 0x171bb7),
    (17, 0x3cbb7),
    (18, 0xf3b7),
    (19, 0x1f23ecf),
    (20, 0x4f0fb7),
    (21, 0x5c7b7),
    (22, 0x54f29ecf),
    (23, 0x13cae77),
    (37, 0x46f1a5e3cf),
    (39, 0xc2aabbc85de5c5f),
    (55, 0x156b27c594f8cf19f),
    (58, 0x1317c62f91f23f),
    (61, 0x349f263e53c9f),
    (64, 0x146f293e4bc9f),
    (67, 0xcbc99793c9f)])
  decide +kernel

theorem sweepPiece62 : Region 4 10 0x92000492fec000000 := by
  apply accepted_sound (j := 7) (xs := [
    (26, 0x171e77),
    (27, 0x73b7),
    (29, 0x47c679cf),
    (30, 0x7cecf),
    (31, 0x11f23e71f),
    (32, 0x53c8f9cf),
    (33, 0x15c79cf),
    (34, 0x53ca7972f),
    (35, 0x13ca79cf),
    (37, 0x4bca5e3cf),
    (40, 0x73c6378dc9f),
    (43, 0x11f18f87c9f),
    (46, 0x14f23e5c9f),
    (61, 0xd27c664f947ca3f),
    (64, 0x4c67c98cf94bca5f),
    (67, 0x11c9f264f8cbc99f)])
  decide +kernel

theorem sweepPiece66 : Region 5 10 0x92000492fec000000 := by
  apply accepted_sound (j := 7) (xs := [
    (26, 0x3c7b7),
    (27, 0x73b7),
    (29, 0x47c679cf),
    (30, 0xf3b7),
    (31, 0x11f23e71f),
    (32, 0x53c8f9cf),
    (33, 0x5c7b7),
    (34, 0x14f28f9cf),
    (35, 0x13ca79cf),
    (37, 0x12f2979cf),
    (40, 0x73c6378dc9f),
    (43, 0x11f18f8f2f),
    (46, 0x53c8f971f),
    (61, 0x349f28f94f29f),
    (64, 0x4cbca4f93c9f),
    (67, 0x327c99793c9f)])
  decide +kernel

theorem sweepPiece500 : Region 33 8 0x2f000 := by
  apply accepted_sound (j := 2) (xs := [
    (12, 0xab),
    (13, 0x33b7),
    (14, 0x1cbb7),
    (15, 0x3cbb7),
    (17, 0x1c7b7)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
