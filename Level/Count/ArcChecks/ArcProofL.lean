module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece179 : Region 3 7 0x1000000000000000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (168, 0xcc9c664bc664b8cc97f1992e3325e3325c664bf93271993c664e3327f19938cc9e3327264ff)])
  decide +kernel

theorem sweepPiece426 : Region 3 5 0x1000000000000000000000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (168, 0xcc9c664bc664b8cc97f1992e3325e3325c992fe4c9c664f19939327f19938cc9e3327264ff)])
  decide +kernel

theorem sweepPiece393 : Region 5 6 0x1000080000000000000000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (151, 0x4c9c993f264e4c9f9327264fc9939327f),
    (168, 0x4ca72993f265394c9f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece540 : Region 3 4 0x1000000000000000000000000000000000000000000 := by
  apply accepted_sound (j := 2) (xs := [
    (168, 0x4c9c993c993931fc99393279327263f949ca3ca3947f29394794728ff)])
  decide +kernel

theorem sweepPiece31 : Region 1 10 0x80002000000000000000000000000000000000 := by
  apply accepted_sound (j := 9) (xs := [
    (133, 0x3271971938cbf1938cb932c65f8c719719632fc658cb8cb197f),
    (151, 0x32c972594bc964b92c97f1964b92c9792c972592fe3325c964bc964b92c97f1964b92c9792c972592ff)])
  decide +kernel

theorem sweepPiece280 : Region 3 6 0x80400000000000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (142, 0x4c67198cfc98ce3319f9327264fc9939327f),
    (151, 0x32c8dc9651bc9651b92ca5fc9651b92ca5e4b28dc9652fe4c972592f2592e4b25fc964b92c9792c972592ff)])
  decide +kernel

theorem sweepPiece61 : Region 2 9 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (151, 0xcb23725946f19651b92ca37f19651b92ca3792ca372594bf8cb25c9651bc65946e4b28dfc6592e4b28de4b28dc9652ff)])
  decide +kernel

theorem sweepPiece425 : Region 3 5 0x80400000000000000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (142, 0x4c9c993f264e4c9f9327264fc9939327f),
    (151, 0x1325c993c992e2c9fc992e4c9e4c9c593f8c718f18e31fc638c78c718ff)])
  decide +kernel

theorem sweepPiece89 : Region 2 8 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (151, 0x32c9725946f25946e4b297f19651b92ca3792ca372594bf8cb25c9651bc964b92c97f1964b92c9792ca372592ff)])
  decide +kernel

theorem sweepPiece42 : Region 1 9 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 8) (xs := [
    (151, 0x32c9725946f19652e4b297f1964b92ca3792ca372594bf8cc972594bc964b92c97f1964b92c9792c972592ff)])
  decide +kernel

theorem sweepPiece58 : Region 2 9 0x80000000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (127, 0x12ca72653c965394c69fc9653931a792ca7298d3f92c9c994f2594e4ca7f2594e4ca79329c994ff)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
