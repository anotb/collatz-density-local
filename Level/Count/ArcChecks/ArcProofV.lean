module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece353 : Region 4 6 0x92490000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (88, 0x4c97c992f9327c993f),
    (91, 0x1327c664f9327c993f),
    (94, 0x4c9f264f9327c993f),
    (97, 0x4c9f264f9327c993f),
    (100, 0x1323c8e47f2390f91c9f931c63f18e327f),
    (103, 0x4c8f264fc991e4c9f947263f2638c7f)])
  decide +kernel

theorem sweepPiece17 : Region 0 10 0x92400000000000000000000000 := by
  apply accepted_sound (j := 10) (xs := [
    (94, 0x4c9c993f264e4c9f9327264fc9939327f),
    (97, 0x4c9c993f264e4c9f9327264fc9939327f),
    (100, 0x4c9c993f264e4c9f9327264fc9939327f),
    (103, 0x4c9c993f264e4c9f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece105 : Region 5 9 0x92080000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (91, 0xcc97c6632f9327c993f),
    (97, 0x4721f2391fc8e43e4723f9327193f264e327f),
    (100, 0x5323c8e43fca64791c8fe4c7264fc9939327f),
    (103, 0x5323ca647f2991e5323f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece56 : Region 2 9 0x92000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (97, 0x14721f21e43fc8e43e43c63f9323c991fc99391c8ff),
    (100, 0x54c87ca390ff28e43e4721fe5327264fca6479327f),
    (103, 0x5328f2990ff2991e51c87f93272993f264e4c8ff)])
  decide +kernel

theorem sweepPiece71 : Region 3 9 0x12490000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (88, 0x13272637c98ce4cbe32c997c6594bf),
    (91, 0x327264fc64e4c6f8c9c65f1964cbf),
    (94, 0x4c9c64fc64e4c9f8c7193f1938cbf),
    (97, 0x4c7264fc9939327e4c7193f18e327f),
    (100, 0x1327264fc9939327e4c7263f2638c7f)])
  decide +kernel

theorem sweepPiece174 : Region 3 7 0x490000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (100, 0x1323c8e4fc991e4727e4c718fc98e327f),
    (103, 0x1323c991fc991e4c9f931c98fc98e4c7f),
    (106, 0x53272647f264e4c8fe527263f264e4c7f)])
  decide +kernel

theorem sweepPiece98 : Region 8 10 0x12000002400012000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (49, 0x152f2a3e4f29f),
    (52, 0xcaf295e4f25f),
    (70, 0x11c8fc8e4f8c9f193f),
    (73, 0x5323f2647e4c7c993f),
    (97, 0x1323c8e47f2390f91c8fe4c7193f264e327f),
    (100, 0x5323c991fc991e4723f931c993f2639327f)])
  decide +kernel

theorem sweepPiece276 : Region 3 6 0x100124800000000000000000c0 := by
  apply accepted_sound (j := 4) (xs := [
    (6, 0x1),
    (7, 0xab),
    (79, 0x14ca3f28e51f9327c993f),
    (82, 0x14b29f29651f9327c993f),
    (85, 0x14b297ca594f9327c993f),
    (88, 0xcb297c9652f9327c993f),
    (100, 0x4721f21e43fc8e43e43c8fe4c9c993f264e327f)])
  decide +kernel

theorem sweepPiece26 : Region 1 10 0x2492480000000000000000000 := by
  apply accepted_sound (j := 9) (xs := [
    (79, 0x4c9f264f9327c993f),
    (82, 0x4c9f264f9327c993f),
    (85, 0x4c9f264f9327c993f),
    (88, 0x4c9f264f9327c993f),
    (91, 0x4c9f264f9327c993f),
    (94, 0x4c9c64fc9938c9f931c64fc64e327f),
    (97, 0x4c9c993f2639327e4c7264fc98e327f)])
  decide +kernel

theorem sweepPiece390 : Region 5 6 0x24924924924900000000000c0 := by
  apply accepted_sound (j := 3) (xs := [
    (6, 0xab),
    (7, 0x2db),
    (52, 0x54bca9e72f),
    (55, 0x4bc979cf),
    (58, 0x33c679cf),
    (61, 0x11f279cf),
    (64, 0x4f279cf),
    (67, 0x4f279cf),
    (70, 0x4f279cf),
    (73, 0xc7c6793c9f),
    (76, 0x147c8f93c9f),
    (79, 0x14bca793c9f),
    (82, 0x13c9793c9f),
    (85, 0x4f2793c9f),
    (88, 0x4f2793c9f),
    (91, 0x4f2793c9f),
    (94, 0x4f2793c9f),
    (97, 0x4f2793c9f)])
  decide +kernel

theorem sweepPiece173 : Region 3 7 0x2480012000000000000000100 := by
  apply accepted_sound (j := 5) (xs := [
    (8, 0xab),
    (73, 0x51c8fc8e31f931f193f),
    (76, 0x5323f28e47e4c9f263f),
    (91, 0x10f19c8e1cfc878ce4c39f8cb265f1964cbf),
    (94, 0x11c8f21e33f239390f19f8c9c65f1938cbf),
    (97, 0x11c9c8e47f2391e4727e31c64fc64e327f)])
  decide +kernel

theorem sweepPiece101 : Region 9 10 0x12000002400012000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (49, 0x152f2a3e4f29f),
    (52, 0xcaf29793c9f),
    (70, 0x4723f2393e327c65f),
    (73, 0x14c9f2647e4c7c63f),
    (97, 0x131c8e4fc9938727e4c7193f18e327f),
    (100, 0x4c8f264fc9879327e4c7263f2638c7f)])
  decide +kernel

theorem sweepPiece34 : Region 1 9 0x2490000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (88, 0x4719c8e33f238ce4c67e4c9c997c9939327f),
    (91, 0x11c8f2633f239391c67e327264fc9939327f),
    (94, 0x11c9c8e47f2391e4727e4c9c64fc9939327f),
    (97, 0x14c8f2393f264e4723f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece126 : Region 7 9 0x12000012400400000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (58, 0x11f18f8f1f),
    (70, 0x4c9f2393e4f19f),
    (73, 0x4c9f2647e4f23f),
    (76, 0x4c9f264f93c9f),
    (97, 0x131c64fc64e327e4718fc98c7f),
    (100, 0x4c7263f2638c9f94723f28e47f)])
  decide +kernel

theorem sweepPiece55 : Region 2 9 0x402492000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (73, 0x14723f28e31f9327c993f),
    (76, 0x14ca3f28e51f9327c993f),
    (79, 0x14b29f29651f9327c993f),
    (82, 0x52ca5f29652f9327c993f),
    (85, 0x32ca5f19652f9327c993f),
    (94, 0x10f21f21e31fc8790f90f19f9323c8e4fc8e479327f)])
  decide +kernel

theorem sweepPiece169 : Region 11 9 0x1248fd494a9800 := by
  apply accepted_sound (j := 5) (xs := [
    (11, 0x1cbb7),
    (12, 0xbcbb7),
    (15, 0xcf0de77),
    (17, 0x1cf0e7b2f),
    (19, 0x7cbb7),
    (22, 0x15c7b7),
    (24, 0x172bb7),
    (27, 0xbc97b7),
    (30, 0xdc67b7),
    (32, 0x45f1679cf),
    (34, 0x145f285be71f),
    (35, 0x14f23e77),
    (36, 0x574bca2f972f),
    (37, 0x14bca79cf),
    (38, 0x4bca7b7),
    (39, 0x46f2979cf),
    (43, 0x73c679cf),
    (46, 0x47c8f9cf),
    (49, 0x53ca79cf),
    (52, 0x14af2a5e4bc9f)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
