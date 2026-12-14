module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece183 : Region 6 8 0x92000010000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (88, 0xcb25f2592f9327c993f),
    (109, 0x5329ca64fca6539327e527293f2939327f),
    (112, 0x1329ca653f264e5329f9327293f264e527f),
    (115, 0x12ca7264fc994e4c9f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece354 : Region 4 6 0x92400000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (106, 0x4c9c991fc9939327e527263f28e4c7f),
    (109, 0x4c9c993f264e4c9f949ca3f293947f),
    (112, 0x1327264fc9939327e52ca4fca4e527f),
    (115, 0x1327264fc9939327e4cb297c996527f)])
  decide +kernel

theorem sweepPiece536 : Region 3 4 0x12492000000000000000000000000 := by
  apply accepted_sound (j := 2) (xs := [
    (97, 0x31c65f18e32f9327c993f),
    (100, 0xc718fc638c9f9327c993f),
    (103, 0x4c718fc98e31f9327c993f),
    (106, 0x51c98fca3931f9327c993f),
    (109, 0x149ca3f293931f9327c993f),
    (112, 0x5329ca651fca65394c8fe4c9c993f2939327f)])
  decide +kernel

theorem sweepPiece218 : Region 8 8 0x10000000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (124, 0xcaca5725654afc9594ae4aca97e4b25c964bf2592e4b297f)])
  decide +kernel

theorem sweepPiece35 : Region 1 9 0x10090000000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (100, 0x1323ca647f2991e4c9f9327264fc9939327f),
    (103, 0x14ca72647f264e5323f9327264fc9939327f),
    (112, 0x14ca72a4f2994e34c9fca6538d49e53271a647f9329ca972a59527f2995952e54b2a4ff)])
  decide +kernel

theorem sweepPiece18 : Region 0 10 0x12400000000000000000000000000 := by
  apply accepted_sound (j := 10) (xs := [
    (106, 0x4c9c993f264e4c9f9327264fc9939327f),
    (109, 0x4c9c994fc994e4c9f9327264fc9939327f),
    (112, 0x5329ca64f2994e5327f2994e549e5329ca64fe4ca72a5ca656549fc994e549e532ca64ff)])
  decide +kernel

theorem sweepPiece231 : Region 9 8 0x10000000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (124, 0x12c972594bf2594b92ca5f9325c964fc992e4b27f)])
  decide +kernel

theorem sweepPiece154 : Region 9 9 0x92000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (109, 0x14ca729947f2994e5323f9327264fc9939327f),
    (112, 0x14b29ca653f2994e5329f9327264fc9939327f),
    (115, 0x4b29ca653f2594e5329f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece20 : Region 0 10 0x400000000000000000000000000000 := by
  apply accepted_sound (j := 10) (xs := [
    (118, 0x14c69ca6347ca634e5329fca634e5329e531a3c6994fe4ca7298d3ca634e5329fca634e5329e531a72994ff)])
  decide +kernel

theorem sweepPiece63 : Region 4 10 0x80000090000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (88, 0xc9c997c9964cbe32c997c6594bf),
    (91, 0x327264fc64e4cbe327197c658cbf),
    (115, 0x14aca972a5654fca5654b952ca9f92b29729654fca565394b2a7f)])
  decide +kernel

theorem sweepPiece72 : Region 3 9 0x12480000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (103, 0x4c9c993f264e4c9f949c98fc98e4c7f),
    (106, 0x1327264fc9939327e527264fca4e4c7f),
    (109, 0x4c9c993f264e4c9f9327293f2939327f),
    (112, 0x4c9c993f264e4c9f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece46 : Region 3 10 0x402000000000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (109, 0x4c9ca653f264e5329f9327264fc9939327f),
    (118, 0x4b2972594bf2594b94b29f92c972593f2592e4b27f)])
  decide +kernel

theorem sweepPiece212 : Region 4 7 0x2490000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (100, 0x5321f2390ff2390f90f23f931c993f264e327f),
    (103, 0x5323c991fca64791c87f9327263f2639327f),
    (106, 0x5323ca647f2991e5323f9327263f264e4c7f),
    (109, 0x14ca72991fca6539323f949c993f2939327f)])
  decide +kernel

theorem sweepPiece147 : Region 8 9 0x2000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (121, 0x12b295c95952fc95952e52b2a5f92c972594bf2594b92ca7f)])
  decide +kernel

theorem sweepPiece451 : Region 56 9 0x2801 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x557677),
    (11, 0xab),
    (13, 0x33b7)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
