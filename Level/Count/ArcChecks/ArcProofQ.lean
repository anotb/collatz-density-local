module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece60 : Region 2 9 0x2000000000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (133, 0x4b272594f2594e4b29fc965392ca792ca72653f8b272593c964e4ca7f25938b2792c9c994ff)])
  decide +kernel

theorem sweepPiece109 : Region 5 9 0x2000000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (133, 0x12c9c9653c96539329fc964e4b29e4b29c995f8b27165c964e32bf164e32e2c9c657f)])
  decide +kernel

theorem sweepPiece87 : Region 2 8 0x10000000400000000000000000001c00 := by
  apply accepted_sound (j := 6) (xs := [
    (10, 0xdb7),
    (11, 0x2f3b7),
    (12, 0xbc7b7),
    (94, 0x10f21f21e31fc878c790f19f9327264fc9939327f),
    (124, 0x4b29ca634f2634e531a7f2594e531a794c69ca653f92ca72653c994e5329fc994e5329e4ca72994ff)])
  decide +kernel

theorem sweepPiece175 : Region 3 7 0x10400000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (118, 0x14aca93ca653952fca653952e5329ca9f92b297295953f29594b94b2a7f),
    (124, 0x4b29ca634f2634e5329fc994e5329e531a72994fe32b2653c6564ca7f1959329e4caca97f)])
  decide +kernel

theorem sweepPiece140 : Region 4 8 0x10400000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (118, 0x146b2a53ca653952fca5654b94ca72a7e4aca5ca5654fc9594b94b2a7f),
    (124, 0x12ca7298d3c98d394ca7f265394c69e4c69ca653f8cac995c6564ca7f1959329e4caca657f)])
  decide +kernel

theorem sweepPiece59 : Region 2 9 0x400000000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (130, 0x12c9c9653c96539329fc96539329e4b29c994fe4b27195c964e4cafc964e32b8b272657f)])
  decide +kernel

theorem sweepPiece68 : Region 5 10 0x12000000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (121, 0x132b2994f26565329fc99594ca79329ca64fe32b265725652bf19594ae4caca97f),
    (124, 0x32b295c656529fc65652b94aca94fe32c972594bf19652e4b297f)])
  decide +kernel

theorem sweepPiece289 : Region 6 7 0x12400002000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (97, 0x4c9f264f9327c993f),
    (118, 0x1327264fc9939327e32c997c9964cbf),
    (121, 0x1327264fc9939327e327265f264e4cbf),
    (124, 0x4b25c964bf2592e4b29f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece423 : Region 3 5 0x12400000000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (118, 0x1329c994fc994e4c9f9327264fc9939327f),
    (121, 0x4b2972594fc965394b29f9327264fc9939327f),
    (124, 0x4aca5c9652fc9652e4b297e4c972593f2592e4b27f)])
  decide +kernel

theorem sweepPiece161 : Region 5 8 0x2480000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (115, 0x52b2a729653f29654e532a7e4b272653f2594e4ca7f),
    (118, 0x4b29729654fc965394b2a7e4b272593f259392ca7f),
    (121, 0x12b2a53ca5654bf25654a794aca97e4b2972594bf2594b92ca7f)])
  decide +kernel

theorem sweepPiece64 : Region 4 10 0x2400000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (118, 0x14aca653c994e54bf295952b94ca72a5f92b295ca5654bf25652e52b2a7f),
    (121, 0x1329ca634f2634e5329fc98d394c69e531a72994fe32b2653c99594ca7f26565329e4ca72997f)])
  decide +kernel

theorem sweepPiece391 : Region 5 6 0x2492490000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (100, 0x4c9f264f9327c993f),
    (103, 0x4c9f264f9327c993f),
    (106, 0x4c9f264f9327c993f),
    (109, 0x4c9f264f9327c993f),
    (112, 0x4c9f264f9327c993f),
    (115, 0x4c9f264f9327c993f),
    (118, 0x4c9f264f9327c993f),
    (121, 0x4c9f264f9327c993f)])
  decide +kernel

theorem sweepPiece194 : Region 7 8 0x2092000010000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (88, 0x4c9f264f94f29f),
    (109, 0x4c9ca4fca4e4c9f94b293f293947f),
    (112, 0x4cb264fc993949f932ca5f296527f),
    (115, 0x1327264fc9939327e4cb265f26594bf),
    (121, 0x4c9c993f264e4c9f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece80 : Region 1 7 0x300 := by
  apply accepted_sound (j := 6) (xs := [
    (8, 0x1),
    (9, 0x357)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
