module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece215 : Region 4 7 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (151, 0x32c8dc9651bc9651b92ca5fc9646e4b28de4b28dc9652fe4c972592f2591b92c97f2592e4b25e4b2372592ff)])
  decide +kernel

theorem sweepPiece24 : Region 0 10 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 10) (xs := [
    (151, 0xcb25c9652f1964b92c97f1964b92ca5e4b2972592fe3325c964bc964b92c97f1964b92c9792c972592ff)])
  decide +kernel

theorem sweepPiece143 : Region 4 8 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (151, 0xcb25c9651bc9646e4b297f2592e4b29792ca372594bf9325c964bc964b92c97f264b92c9792c972592ff)])
  decide +kernel

theorem sweepPiece178 : Region 3 7 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (151, 0x32c972594bc9646e4b297f2592e4b29792ca372594bf9325c964bc964b92c97f264b92c9792c972592ff)])
  decide +kernel

theorem sweepPiece77 : Region 3 9 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 7) (xs := [
    (151, 0xcb25c9652f2592e4b25fc6592e4b25e4b28dc9652fe3325c964bc964b92c97f264b92c9792c972592ff)])
  decide +kernel

theorem sweepPiece118 : Region 3 8 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (151, 0x1325c964bc964b92c97f2592e4b25e4b25c964bf9325c992f264b9325fc992e4c979325c964ff)])
  decide +kernel

theorem sweepPiece164 : Region 5 8 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 5) (xs := [
    (151, 0x4c972592f2592e4b25fc992e4b25e4b25c964bf9325c992f264b9325fc992e4c979325c964ff)])
  decide +kernel

theorem sweepPiece245 : Region 5 7 0x80000000000000000000000000000000000000 := by
  apply accepted_sound (j := 4) (xs := [
    (151, 0x1325c964bc964b92c97f264b92c9792c972593f931c98bc992e31fc98b93179325c64ff)])
  decide +kernel

theorem sweepPiece117 : Region 3 8 0x402000000000000000000000000000000000 := by
  apply accepted_sound (j := 6) (xs := [
    (133, 0x11b29c9653c8d94e4ca7f2365392ca792ca72653f92c9c9653c964e4ca7f259392ca792c9c994ff),
    (142, 0xc9c64f19392c9fc64e2c9e3272597e31c6718e32fc638cb8c7197f)])
  decide +kernel

theorem sweepPiece356 : Region 4 6 0x402400000000000000000000000000000000 := by
  apply accepted_sound (j := 3) (xs := [
    (130, 0x2cb25719592bf19592b8caca57e3325c6592fc664b92c97f),
    (133, 0x2cb195c5964afc59632b8cac95f8cc65c664bf1992e32c97f),
    (142, 0x4c9c993f264e4c9f9327264fc9939327f)])
  decide +kernel

theorem sweepPiece560 : Region 4 4 0x402492492400000000000000000000000000 := by
  apply accepted_sound (j := 1) (xs := [
    (106, 0x4f2793c9f),
    (109, 0x4f2793c9f),
    (112, 0x4f2793c9f),
    (115, 0x4f2793c9f),
    (118, 0x4f2793c9f),
    (121, 0x1327c993e4bca5f),
    (124, 0x4c9f264f9327c993f),
    (127, 0x4c9f264f9327c993f),
    (130, 0x4c9f264f93c9f),
    (133, 0x1327c993e53ca3f),
    (142, 0x4f2793c9f)])
  decide +kernel

theorem sweepPiece290 : Region 12 8 0x497fda800200 := by
  apply accepted_sound (j := 4) (xs := [
    (9, 0xab),
    (23, 0x15c7b7),
    (25, 0x15ca7b7),
    (27, 0x12bca7b7),
    (28, 0xf17b7),
    (30, 0x33c97b7),
    (31, 0x5cbb7),
    (32, 0xc7c59e77),
    (33, 0x47c67b7),
    (34, 0x42df18f9cf),
    (35, 0x11f23ecf),
    (36, 0x13c7b7),
    (37, 0x14f28f9cf),
    (38, 0x13ca7b7),
    (40, 0x10bbc6979cf),
    (43, 0xcf1979cf),
    (46, 0x47c679cf)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
