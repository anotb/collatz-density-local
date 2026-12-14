module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece29 : Region 1 10 0x12000000000000000000000000000000 := by
  apply accepted_sound (j := 9) (xs := [
    (121, 0xcb25c964bf2592e4b297e4c97264fc992e4b27f),
    (124, 0x4b29c995c994e4ca7f2594e4ca7932b2994fe2c9c995c6564ca7f1959329e4cac994ff)])
  decide +kernel

theorem sweepPiece39 : Region 1 9 0x400000000000000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (130, 0x2cb197265932fc9658cae32c995f8cb19719632fc658cb8cb297f)])
  decide +kernel

theorem sweepPiece107 : Region 5 9 0x2480000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (115, 0x4b29c9653f2594e5329f9327264fc9939327f),
    (118, 0x4b2972594fc9652e52ca7e4b272593f25939327f),
    (121, 0x12b295c95952fc9594b94b2a5f92c972594bf2594b92ca7f)])
  decide +kernel

theorem sweepPiece99 : Region 8 10 0x80000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (127, 0x4b29c995c965394c69fc9653931a79329ca634fe4b27195c6564cafc593932b8cac994ff)])
  decide +kernel

theorem sweepPiece67 : Region 5 10 0x480000090000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (88, 0x32c997c9964cbe4c97c993f),
    (91, 0x327197c64e4cbe3327c98cbf),
    (115, 0x4aca97295953f29595394b2a7e4b29c9653f2594e52ca7f),
    (118, 0x4aca95ca5654bf295952e52b2a7e4b2972594fc9652e52ca7f)])
  decide +kernel

theorem sweepPiece102 : Region 9 10 0x80000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (127, 0x4b29c995c994e4ca7f2594e4cae4caca653f8b2c6571964cafc5964ae32b2657f)])
  decide +kernel

theorem sweepPiece115 : Region 3 8 0x2400000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (118, 0x12b2a5ca5654fca5654b9529ca9f92ca5c9653f2594e52ca7f),
    (121, 0x4caca653c99594ca7f26565329e5329ca93f8caca5729594bf25652e52b297f)])
  decide +kernel

theorem sweepPiece321 : Region 7 7 0x12400002000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (97, 0x4c9f264f93c9f),
    (118, 0x32c997c65932f9327c993f),
    (121, 0xc9c65f193932f9327c993f),
    (124, 0x1327264fc9939327e327193f1938cbf)])
  decide +kernel

theorem sweepPiece537 : Region 3 4 0x2480000000000000000000000000000 := by
  apply accepted_sound (j := 2) (xs := [
    (115, 0x5329ca653f2994e5329f9327264fc9939327f),
    (118, 0x12ca72994fca594e5329f9327264fc9939327f),
    (121, 0x12ca72594fc965394b29f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece484 : Region 4 5 0x492492400000000000000000000000 := by
  apply accepted_sound (j := 2) (xs := [
    (94, 0x4c9f264f93c9f),
    (97, 0x4c9f264f93c9f),
    (100, 0x1327c98f93c9f),
    (103, 0x1327ca4f93c9f),
    (106, 0x4c9f264f93c9f),
    (109, 0x4c9f264f93c9f),
    (112, 0x14ca5f2964f9327c993f),
    (115, 0xcb29f2652f9327c993f),
    (118, 0x32c9f1964f9327c993f)])
  decide +kernel

theorem sweepPiece94 : Region 4 9 0x490000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (112, 0x14b2a729953f296539532a3f92ca72653f265394ca7f),
    (115, 0x4b29ca594fca595394b29f92c9c9653f2594e4ca7f),
    (118, 0x4aca97295953f25654b94aca9f92ca5c9653f2594b92ca7f)])
  decide +kernel

theorem sweepPiece122 : Region 6 9 0x80000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (127, 0x4b29c995c6564ca7f2594e4cae32b2994fe2cb25719652bf1964ae32ca57f)])
  decide +kernel

theorem sweepPiece44 : Region 2 10 0x402400000000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (106, 0x14ca729947f2994794c8fe4ca72993f2994e5327f),
    (109, 0x14b29ca653f2994e5328fe4ca72653f265394ca7f),
    (118, 0x12b295ca5654bf295952e52b2a5f92ca5c9652fc9652e52ca7f)])
  decide +kernel

theorem sweepPiece247 : Region 20 9 0x9057ffd0c00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0xab),
    (11, 0x1cbb7),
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
    (28, 0xf17b7),
    (29, 0xcf25e77),
    (30, 0x3727b7),
    (32, 0x11f19e77),
    (34, 0x117c8f9cf),
    (40, 0x46f2979cf),
    (43, 0xcf1979cf)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
