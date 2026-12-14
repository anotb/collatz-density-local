module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece230 : Region 9 8 0x2400002400000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (94, 0x3327c98cf9327c993f),
    (97, 0x4c67c8e4f9327c993f),
    (118, 0x4c9c994fc9939327e4c9c997c9964cbf),
    (121, 0x4b25c964fc964e4b29f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece217 : Region 8 8 0x2400002000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (97, 0x31c64fc638c9f9327c993f),
    (118, 0x12ca72594fc965394b29f9327264fc9939327f),
    (121, 0x12b2972594fc9652e52b2a7e4b25c964fc964e4b27f)])
  decide +kernel

theorem sweepPiece127 : Region 7 9 0x80000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (127, 0x2cb25719594afc65652b8caca57e32c971964bf1964b92c97f)])
  decide +kernel

theorem sweepPiece73 : Region 3 9 0x480000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (115, 0x52b2a5ca94e54fca94e54b952ca8fe4aca5ca5953f29595394b2a7f),
    (118, 0x132b2994f2994e549fc99594ca794ca72a4fe4aca5ca5654bf29594b94aca97f)])
  decide +kernel

theorem sweepPiece65 : Region 4 10 0x10000000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (124, 0x12ca72653c99594ca7f26539329e4caca653f8cb26571959329fc6564cae32b2657f)])
  decide +kernel

theorem sweepPiece422 : Region 3 5 0x92400000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (106, 0x5323ca647f2991e4c8fe4c9c98fc98e4c7f),
    (109, 0x14ca72647f299394c8fe527264fca4e4c7f),
    (112, 0x53272994fca65394c9f9327293f2939327f),
    (115, 0x4ca72993f264e5329f932c993f264e527f)])
  decide +kernel

theorem sweepPiece28 : Region 1 10 0x490000000000000000000000000000 := by
  apply accepted_sound (j := 9) (xs := [
    (112, 0x4c9c993f264e4c9f9327264fc9939327f),
    (115, 0x12c9c964fc964e4b29f9327264fc9939327f),
    (118, 0x4b2972594bf2594b94b297e4b25c9652fc964b92ca7f)])
  decide +kernel

theorem sweepPiece114 : Region 3 8 0x92000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (109, 0x1532a72a650ff2a6547953287f9329ca653f2994e5327f),
    (112, 0x52ca9ca9951fca59539532a3f92ca72653f265394ca7f),
    (115, 0x14b2a729654fca595394b29f92c9c9653f2594e4ca7f)])
  decide +kernel

theorem sweepPiece242 : Region 5 7 0x492000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (109, 0x149ca4fca4e51f9327c993f),
    (112, 0x132ca4fca5949f9327c993f),
    (115, 0x4cb265f265949f9327c993f),
    (118, 0x12ca729654fc9654e52ca7e4c9c993f25939327f)])
  decide +kernel

theorem sweepPiece37 : Region 1 9 0x2000000000000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (121, 0x4b29ca634f298d394ca7f2634e531a794c69ca653f9329ca653c994e5329fc994e5329e4ca72994ff)])
  decide +kernel

theorem sweepPiece21 : Region 0 10 0x2000000000000000000000000000000 := by
  apply accepted_sound (j := 10) (xs := [
    (121, 0x12ca72994f265394ca7f265394ca794ca72994fe4b29ca653c994e5329fc994e5329e4ca72994ff)])
  decide +kernel

theorem sweepPiece74 : Region 3 9 0x2000000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (121, 0x4c69ca634f298d394ca7f2634e5329e531a72994fe4cac994f265394ca7f26565329e4ca72997f)])
  decide +kernel

theorem sweepPiece146 : Region 8 9 0x92000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (109, 0x1532a72a651fca9951e54c8fe4ca72993f26539327f),
    (112, 0x52ca72a654fca654e54ca3f9329c994fc99394ca7f),
    (115, 0x12ca9ca594fca595394ca7e4b272653f2594e4ca7f)])
  decide +kernel

theorem sweepPiece70 : Region 3 9 0x2492492000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (61, 0x6cc9f1992f947ca3f),
    (64, 0x4c67c6633e52f293f),
    (67, 0x11c9f2633e32f265f),
    (70, 0x4c8fc993e31f193f),
    (73, 0x5327c993e4c7c63f),
    (76, 0x1327c993e527ca3f),
    (79, 0x1327c993e4cbc993f),
    (82, 0x4c9f264f9327c993f),
    (85, 0x4c9f264f9327c993f)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
