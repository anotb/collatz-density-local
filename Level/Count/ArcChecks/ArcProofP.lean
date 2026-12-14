module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece40 : Region 1 9 0x2000000000000000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (133, 0x46ca5ca3653ca2d94e52c69fca2d94e51b29e516ca729634fe46ca723653ca365392ca7f2365392ca7946ca72594ff)])
  decide +kernel

theorem sweepPiece213 : Region 4 7 0x80090000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (112, 0x14ca72994fca64e5329f9327264fc9939327f),
    (115, 0x12ca7264fc965394c9f9327264fc9939327f),
    (127, 0x4b29c98d3c994e531a7f2594e531a7932b2994fe2cb195c6564cafc6564cae32b2657f)])
  decide +kernel

theorem sweepPiece278 : Region 3 6 0x80090000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (112, 0x14ca72994fca65394ca3f9327264fc9939327f),
    (115, 0x4b29ca64fca594e5329f9327264fc9939327f),
    (127, 0x12ca72634f265394ca7f265394c69e4caca653f8cb257195932bf195932b8caca57f)])
  decide +kernel

theorem sweepPiece141 : Region 4 8 0x480000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (127, 0x4b29c995c9959329fc9653932b932b2994fe2cb25719652bf1964ae32ca57f),
    (130, 0xb2c657165652bf259632b8caca57e331971964bf1992e32c97f)])
  decide +kernel

theorem sweepPiece243 : Region 5 7 0x92000000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (121, 0x4aca5c95952fc9652e52b2a7e4b25c964fc964e4b27f),
    (124, 0x32b295c959529fc959529e52b2a5f92c972594bf2592e4b297f),
    (127, 0xcb25c9652fc6592e4aca5f8cc97264bf264b92c97f)])
  decide +kernel

theorem sweepPiece22 : Region 0 10 0x90000000000000000000000000000000 := by
  apply accepted_sound (j := 10) (xs := [
    (124, 0x12ca72653c994e5329fc96539329e4ca72994fe4b272653c994e4ca7f264e4ca79329c994ff),
    (127, 0x4b2726571964ca7f2593932e32c994fe4c9c65c65932fc64e4cb8cb264ff)])
  decide +kernel

theorem sweepPiece355 : Region 4 6 0x92400000000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (118, 0x4c9c993f264e4c9f932c997c9964cbf),
    (121, 0x1327264fc9939327e4c9c993f264e4cbf),
    (124, 0x4b25c9652fc9652e4b29f9327264fc9939327f),
    (127, 0x4c9c993f264e4c9f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece176 : Region 3 7 0x480000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (127, 0x4b29c995c99594ca7f26539329e4caca653f8cb25c6594bf1964ae4b297f),
    (130, 0x32c65719594afc6592b8caca5f8cc971964bf1992e32c97f)])
  decide +kernel

theorem sweepPiece30 : Region 1 10 0x480000000000000000000000000000000 := by
  apply accepted_sound (j := 9) (xs := [
    (127, 0x12cb195c65932bf25964cae32b2653f8cb19719652fc658cb8cb297f),
    (130, 0x32c65c658cbf19632e32c997e3319719632fc6632e32c97f)])
  decide +kernel

theorem sweepPiece96 : Region 4 9 0x2000000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (133, 0x46c9c9653c8d94e4b29fc8d94e4b29e46ca72653f92c9c9653c964e4ca7f259392ca792c9c994ff)])
  decide +kernel

theorem sweepPiece75 : Region 3 9 0x90000000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (124, 0x4b29c994f26565329fc994e5329e4caca653f8cac995c6564ca7f1959329e4caca57f),
    (127, 0x12cb2657265652bf2595932b8caca53f8cb25c6594bf1964b8cb297f)])
  decide +kernel

theorem sweepPiece244 : Region 5 7 0x2400000000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (130, 0xcc971964bf1992e4b25f9327264fc9939327f),
    (133, 0xcc65c664bf1992e32c97e3327264fc9939327f)])
  decide +kernel

theorem sweepPiece43 : Region 2 10 0x4900000920112c0000000 := by
  apply accepted_sound (j := 8) (xs := [
    (30, 0x1f0f9cf),
    (31, 0x5c79cf),
    (33, 0x53ca79cf),
    (36, 0x2f279cf),
    (40, 0x33c679cf),
    (49, 0x14af29792f29f),
    (52, 0xcbc65e4f25f),
    (55, 0xc7c6793c9f),
    (76, 0x5328fca651f9327c993f),
    (79, 0x52ca7ca594f9327c993f),
    (82, 0x12ca5f29652f9327c993f)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
