module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece538 : Region 3 4 0x2490000000000000000000000000000000 := by
  apply accepted_sound (j := 2) (xs := [
    (124, 0x12b2972594bf2594b94b29f9325c964fc964e4b27f),
    (127, 0x12c972592fc964b92c9f9327264fc9939327f),
    (130, 0x4c9c993f264e327e4c8fc8e47f),
    (133, 0x4c9c993f264e4c9f931c98fca38c7f)])
  decide +kernel

theorem sweepPiece424 : Region 3 5 0x2480000000000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (127, 0x4c9c993f264e4c9f9327264fc9939327f),
    (130, 0x2cb25719594afc6564ae32b295f8cc971964bf1964b92c97f),
    (133, 0xb2c657259592bf1658cae32b295f8cc65c664bf1992e32c97f)])
  decide +kernel

theorem sweepPiece522 : Region 5 5 0x2492492492480000000000000000000000 := by
  apply accepted_sound (j := 2) (xs := [
    (91, 0x13cb9cf),
    (94, 0x4f279cf),
    (97, 0x4f279cf),
    (100, 0x4f279cf),
    (103, 0x4f279cf),
    (106, 0x4f279cf),
    (109, 0x4f279cf),
    (112, 0x4f2793c9f),
    (115, 0x4f2793c9f),
    (118, 0x4f2793c9f),
    (121, 0x4f2793c9f),
    (124, 0x327c64f93c9f),
    (127, 0x131f18f93c9f),
    (130, 0x4f2793c9f),
    (133, 0x4bca793c9f)])
  decide +kernel

theorem sweepPiece214 : Region 4 7 0x2400000000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (130, 0x4b29c657259594afc9653932b8caca53f8cb1971964afc6592e32c97f),
    (133, 0x12c9c9653c9653932bf2593932b92ca72657e2cc65c59632fc59632e32c97f)])
  decide +kernel

theorem sweepPiece108 : Region 5 9 0x480000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (127, 0x12ca726572594e531a7f2594e4c69e4ca7298d3f92c9c995c6564ca7f1653932b8cac994ff),
    (130, 0x4b2726572594e4cafc9653932b92ca72653f8b2719716592bf1658cae32ca57f)])
  decide +kernel

theorem sweepPiece95 : Region 4 9 0x402000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (121, 0xcaca653ca5654a7f26565329e529ca97e32ca5725652fc9594ae52b297f),
    (130, 0x46ca72594f2594e4ca7f236539329e4b29ca634fe4b27194f2593932bf2593932b8b29c994ff)])
  decide +kernel

theorem sweepPiece279 : Region 3 6 0x2400000000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (130, 0x12cac657265652bf259594ae32b295f8cb25c6592fc6592e32c97f),
    (133, 0xb2c995c9653932bf25964cae4b2b2657e331971964bf19632e32c97f)])
  decide +kernel

theorem sweepPiece162 : Region 5 8 0x490000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (124, 0xcaca5725654a7f19594ae52b2a4fe32c972594bf2592e4b297f),
    (127, 0x32c9719652fc6592e4b297e3325c992fc664b92c97f),
    (130, 0xcc971964bf1992e32c97e4c9c993f264e4c97f)])
  decide +kernel

theorem sweepPiece23 : Region 0 10 0x2400000000000000000000000000000000 := by
  apply accepted_sound (j := 10) (xs := [
    (130, 0x3271971964cbf19632e32c997e32c65c658cbf19632e32c997f),
    (133, 0x327265c9938cbf1938cb9327265f8c9c65c64e32fc64e32e327197f)])
  decide +kernel

theorem sweepPiece116 : Region 3 8 0x410000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (124, 0x32b295c959529fc65652b94aca93f8cb25c9652fc9652e4b297f),
    (130, 0x11b29c9653c96539329fc96539329e4b29ca634fe4b27194f2593932bf2593932b8b29c994ff)])
  decide +kernel

theorem sweepPiece76 : Region 3 9 0x2400000000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (130, 0x32c65c6592fc658cb8cb297e331971964bf1992e32c97f),
    (133, 0x2c9c65c9658cafc59632e4cb197e3319719632fc658cb8cb197f)])
  decide +kernel

theorem sweepPiece38 : Region 1 9 0x90000000000000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (124, 0x12ca72653c994e5329fc965394ca79329ca653f92ca72653c994e4ca7f26539329e4cac994ff),
    (127, 0x4b29c995c96539329fc9653932b9329c994fe4b271971964cafc593932e32c994ff)])
  decide +kernel

theorem sweepPiece13 : Region 0 9 0xfefff00000 := by
  apply accepted_sound (j := 9) (xs := [
    (20, 0xab),
    (21, 0xdb7),
    (22, 0xdb7),
    (23, 0xdb7),
    (24, 0x73b7),
    (25, 0x73b7),
    (26, 0xdb7),
    (27, 0xf1b9cf),
    (28, 0xf39cf),
    (29, 0x145f18f91f23f),
    (30, 0x51f23e4f23f),
    (31, 0x53c8f9cf),
    (33, 0x14bca794f29f),
    (34, 0x4bca79cf),
    (35, 0x142ef0aaae8de4bca5f),
    (36, 0xcbc9792f25f),
    (37, 0x13c979cf),
    (38, 0x1cbc6155de32f25f),
    (39, 0x33c65e33c9f)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
