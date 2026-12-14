module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece57 : Region 2 9 0x12400000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (106, 0x14ca3ca651fca651e5323f9329c993f29939327f),
    (109, 0x52ca729947f2994e5328fe4c9c994fc994e5327f),
    (112, 0x14b29ca594fca594e5329f92c9c994fc994e4ca7f)])
  decide +kernel

theorem sweepPiece106 : Region 5 9 0x12400000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (106, 0x5329ca647f2991e5323f9327264fc9939327f),
    (109, 0x5329ca653f2994e5323f9327264fc9939327f),
    (112, 0x4b29ca653f2994e5329f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece184 : Region 6 8 0x2000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (121, 0x12ca5c9652fc9652e4b29f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece93 : Region 4 9 0x2480000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (103, 0x54ca3ca8e43fca990f94721fe53272991fca64e4c8ff),
    (106, 0x1532a3ca991fca994795321fe5329ca64fca64e5327f),
    (109, 0x14ca9ca9947f2a654795328fe4ca72994fc994e5327f)])
  decide +kernel

theorem sweepPiece27 : Region 1 10 0x2490000000000000000000000000 := by
  apply accepted_sound (j := 9) (xs := [
    (100, 0x4c9c993f264e4c9f9327263f2639327f),
    (103, 0x4c9c993f264e4c9f949c993f264e4c7f),
    (106, 0x4c9c993f264e4c9f9327264fc9939327f),
    (109, 0x4c9c993f264e4c9f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece19 : Region 0 10 0x80000000000000000000000000000 := by
  apply accepted_sound (j := 10) (xs := [
    (115, 0x14c69ca653ca65394c9fca634e5329e5329ca64fe4ca72994f2994e5327f265394c9e5329ca64ff)])
  decide +kernel

theorem sweepPiece45 : Region 3 10 0x4000004900000920112c0000000 := by
  apply accepted_sound (j := 8) (xs := [
    (30, 0x7c79cf),
    (31, 0x73b7),
    (33, 0x57279cf),
    (36, 0xbcb9cf),
    (40, 0x37279cf),
    (49, 0x14bca793c9f),
    (52, 0xcbc9793c9f),
    (55, 0xc7c6793c9f),
    (76, 0x4c9f264f9327c993f),
    (79, 0x4c9f264f9327c993f),
    (82, 0x4c9f264f9327c993f),
    (106, 0x5329c993f2994e4c9f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece241 : Region 5 7 0x492490000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (88, 0x4c9f264f93c9f),
    (91, 0xcb265f265932f9327c993f),
    (94, 0xc9c65f193932f9327c993f),
    (97, 0xc7193f1938c9f9327c993f),
    (100, 0x131c63f2638c9f9327c993f),
    (103, 0x131c98fc98e31f9327c993f),
    (106, 0x149c98fca3931f9327c993f)])
  decide +kernel

theorem sweepPiece36 : Region 1 9 0x80000000000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (115, 0x14c69ca653ca6539527f2994e532794ca71a64fe4ca72a5c994e54bf2653952e532b2a4ff)])
  decide +kernel

theorem sweepPiece113 : Region 3 8 0x480480000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (91, 0x327265f1964cbe4c9f264bf),
    (94, 0xc9c64fc64e32f9327c993f),
    (103, 0x15321f2a390ff2a390f943c87f94c9ca647f2991e4c8ff),
    (106, 0x54ca3ca990ff2a650f951c87f94ca72993f299394c8ff)])
  decide +kernel

theorem sweepPiece277 : Region 3 6 0x2480000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (103, 0x5321f2391fca643e4721fe4c9c993f2639327f),
    (106, 0x14c8f2991fca64794c8fe4c9c993f264e4c7f),
    (109, 0x5329ca647f299479323f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece139 : Region 4 8 0x492000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (97, 0x4c9c8e4fc8e4e4727e4c7193f18e327f),
    (100, 0x1323c993f264791c9f931c98fc98e327f),
    (103, 0x4c9c991fc991e4c9f949c98fc98e4c7f),
    (106, 0x14c9c993f264e4c8fe527263f264e4c7f)])
  decide +kernel

theorem sweepPiece559 : Region 4 4 0x92492492492492408000000002 := by
  apply accepted_sound (j := 1) (xs := [
    (1, 0x1),
    (39, 0x53c8fb7),
    (46, 0x2f1f18de5cf),
    (49, 0x11f18f9cf),
    (52, 0x14f27b7),
    (55, 0x3cbb7),
    (58, 0x73b7),
    (61, 0x73b7),
    (64, 0x73b7),
    (67, 0x4f279cf),
    (70, 0x4f279cf),
    (73, 0x4f279cf),
    (76, 0x13c79cf),
    (79, 0x1cb9cf),
    (82, 0x739cf),
    (85, 0x739cf),
    (88, 0x739cf),
    (91, 0x739cf),
    (94, 0x13c9e3c9f),
    (97, 0x4f2793c9f),
    (100, 0x4f2793c9f),
    (103, 0x4f2793c9f)])
  decide +kernel

theorem sweepPiece159 : Region 5 8 0x92490000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (88, 0x132c997c99652f9327c993f),
    (91, 0x32c997c65932f9327c993f),
    (94, 0x327197c64e32f9327c993f),
    (97, 0xc7193f1938c9f9327c993f),
    (100, 0x131c63f2638c9f9327c993f),
    (103, 0x147263f263931f9327c993f)])
  decide +kernel

theorem sweepPiece170 : Region 11 9 0x80000480000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (55, 0x2cbc65793c9f),
    (58, 0x31f18f93c9f),
    (79, 0x1329f264f94bc93f)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
