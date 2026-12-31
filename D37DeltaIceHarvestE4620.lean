module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E4620CoreAt6221 : Lite.pack row 6221 8 = true := by decide +kernel
theorem E4620CoreAt6229 : Lite.pack row 6229 8 = true := by decide +kernel
theorem E4620CoreAt6237 : Lite.pack row 6237 8 = true := by decide +kernel
theorem E4620CoreAt6245 : Lite.pack row 6245 8 = true := by decide +kernel
theorem E4620CoreAt6253 : Lite.pack row 6253 8 = true := by decide +kernel
theorem E4620CoreAt6261 : Lite.pack row 6261 8 = true := by decide +kernel
theorem E4620CoreAt6269 : Lite.pack row 6269 8 = true := by decide +kernel
theorem E4620CoreAt6277 : Lite.pack row 6277 8 = true := by decide +kernel
theorem E4620CoreAt6285 : Lite.pack row 6285 8 = true := by decide +kernel
theorem E4620CoreAt6293 : Lite.pack row 6293 8 = true := by decide +kernel
theorem E4620CoreAt6301 : Lite.pack row 6301 8 = true := by decide +kernel
theorem E4620CoreAt6309 : Lite.pack row 6309 8 = true := by decide +kernel
theorem E4620CoreAt6317 : Lite.pack row 6317 8 = true := by decide +kernel
theorem E4620CoreAt6325 : Lite.pack row 6325 8 = true := by decide +kernel
theorem E4620CoreAt6333 : Lite.pack row 6333 8 = true := by decide +kernel
theorem E4620CoreAt6341 : Lite.pack row 6341 8 = true := by decide +kernel
theorem E4620CoreAt6349 : Lite.pack row 6349 8 = true := by decide +kernel
theorem E4620CoreAt6357 : Lite.pack row 6357 8 = true := by decide +kernel
theorem E4620CoreAt6365 : Lite.pack row 6365 8 = true := by decide +kernel
theorem E4620CoreAt6373 : Lite.pack row 6373 8 = true := by decide +kernel
theorem E4620CoreAt6381 : Lite.pack row 6381 8 = true := by decide +kernel
theorem E4620CoreAt6389 : Lite.pack row 6389 8 = true := by decide +kernel
theorem E4620CoreAt6397 : Lite.pack row 6397 8 = true := by decide +kernel
theorem E4620CoreAt6405 : Lite.pack row 6405 8 = true := by decide +kernel
theorem E4620CoreAt6413 : Lite.pack row 6413 8 = true := by decide +kernel
theorem E4620CoreAt6421 : Lite.pack row 6421 8 = true := by decide +kernel
theorem E4620CoreAt6429 : Lite.pack row 6429 8 = true := by decide +kernel
theorem E4620CoreAt6437 : Lite.pack row 6437 8 = true := by decide +kernel
theorem E4620CoreAt6445 : Lite.pack row 6445 8 = true := by decide +kernel
theorem E4620CoreAt6453 : Lite.pack row 6453 8 = true := by decide +kernel
theorem E4620CoreAt6461 : Lite.pack row 6461 8 = true := by decide +kernel
theorem E4620CoreAt6469 : Lite.pack row 6469 8 = true := by decide +kernel
theorem E4620CoreAt6477 : Lite.pack row 6477 8 = true := by decide +kernel
theorem E4620CoreAt6485 : Lite.pack row 6485 8 = true := by decide +kernel
theorem E4620CoreAt6493 : Lite.pack row 6493 8 = true := by decide +kernel
theorem E4620CoreAt6501 : Lite.pack row 6501 8 = true := by decide +kernel
theorem E4620CoreAt6509 : Lite.pack row 6509 8 = true := by decide +kernel
theorem E4620CoreAt6517 : Lite.pack row 6517 8 = true := by decide +kernel
theorem E4620CoreAt6525 : Lite.pack row 6525 8 = true := by decide +kernel
theorem E4620CoreAt6533 : Lite.pack row 6533 8 = true := by decide +kernel
theorem E4620CoreAt6541 : Lite.pack row 6541 8 = true := by decide +kernel
theorem E4620CoreAt6549 : Lite.pack row 6549 8 = true := by decide +kernel
theorem E4620CoreAt6557 : Lite.pack row 6557 8 = true := by decide +kernel
theorem E4620CoreAt6565 : Lite.pack row 6565 8 = true := by decide +kernel
theorem E4620CoreAt6573 : Lite.pack row 6573 8 = true := by decide +kernel
theorem E4620CoreAt6581 : Lite.pack row 6581 8 = true := by decide +kernel
theorem E4620CoreAt6589 : Lite.pack row 6589 8 = true := by decide +kernel
theorem E4620CoreAt6597 : Lite.pack row 6597 8 = true := by decide +kernel
theorem E4620CoreAt6605 : Lite.pack row 6605 8 = true := by decide +kernel
theorem E4620CoreAt6613 : Lite.pack row 6613 8 = true := by decide +kernel
theorem E4620CoreAt6621 : Lite.pack row 6621 8 = true := by decide +kernel
theorem E4620CoreAt6629 : Lite.pack row 6629 8 = true := by decide +kernel
theorem E4620CoreAt6637 : Lite.pack row 6637 4 = true := by decide +kernel

theorem E4620Core : Lite.pack row 6221 420 = true :=
  (Ladder.pair (f:=row) (a:=6221) (b:=6429) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=6221) (b:=6325) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=6221) (b:=6269) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6221) (b:=6245) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6221) (b:=6229) (n:=8) (m:=16) rfl E4620CoreAt6221 (Ladder.pair (f:=row) (a:=6229) (b:=6237) (n:=8) (m:=8) rfl E4620CoreAt6229 E4620CoreAt6237)) (Ladder.pair (f:=row) (a:=6245) (b:=6253) (n:=8) (m:=16) rfl E4620CoreAt6245 (Ladder.pair (f:=row) (a:=6253) (b:=6261) (n:=8) (m:=8) rfl E4620CoreAt6253 E4620CoreAt6261))) (Ladder.pair (f:=row) (a:=6269) (b:=6293) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6269) (b:=6277) (n:=8) (m:=16) rfl E4620CoreAt6269 (Ladder.pair (f:=row) (a:=6277) (b:=6285) (n:=8) (m:=8) rfl E4620CoreAt6277 E4620CoreAt6285)) (Ladder.pair (f:=row) (a:=6293) (b:=6309) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6293) (b:=6301) (n:=8) (m:=8) rfl E4620CoreAt6293 E4620CoreAt6301) (Ladder.pair (f:=row) (a:=6309) (b:=6317) (n:=8) (m:=8) rfl E4620CoreAt6309 E4620CoreAt6317)))) (Ladder.pair (f:=row) (a:=6325) (b:=6373) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6325) (b:=6349) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6325) (b:=6333) (n:=8) (m:=16) rfl E4620CoreAt6325 (Ladder.pair (f:=row) (a:=6333) (b:=6341) (n:=8) (m:=8) rfl E4620CoreAt6333 E4620CoreAt6341)) (Ladder.pair (f:=row) (a:=6349) (b:=6357) (n:=8) (m:=16) rfl E4620CoreAt6349 (Ladder.pair (f:=row) (a:=6357) (b:=6365) (n:=8) (m:=8) rfl E4620CoreAt6357 E4620CoreAt6365))) (Ladder.pair (f:=row) (a:=6373) (b:=6397) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6373) (b:=6381) (n:=8) (m:=16) rfl E4620CoreAt6373 (Ladder.pair (f:=row) (a:=6381) (b:=6389) (n:=8) (m:=8) rfl E4620CoreAt6381 E4620CoreAt6389)) (Ladder.pair (f:=row) (a:=6397) (b:=6413) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6397) (b:=6405) (n:=8) (m:=8) rfl E4620CoreAt6397 E4620CoreAt6405) (Ladder.pair (f:=row) (a:=6413) (b:=6421) (n:=8) (m:=8) rfl E4620CoreAt6413 E4620CoreAt6421))))) (Ladder.pair (f:=row) (a:=6429) (b:=6533) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=6429) (b:=6477) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6429) (b:=6453) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6429) (b:=6437) (n:=8) (m:=16) rfl E4620CoreAt6429 (Ladder.pair (f:=row) (a:=6437) (b:=6445) (n:=8) (m:=8) rfl E4620CoreAt6437 E4620CoreAt6445)) (Ladder.pair (f:=row) (a:=6453) (b:=6461) (n:=8) (m:=16) rfl E4620CoreAt6453 (Ladder.pair (f:=row) (a:=6461) (b:=6469) (n:=8) (m:=8) rfl E4620CoreAt6461 E4620CoreAt6469))) (Ladder.pair (f:=row) (a:=6477) (b:=6501) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6477) (b:=6485) (n:=8) (m:=16) rfl E4620CoreAt6477 (Ladder.pair (f:=row) (a:=6485) (b:=6493) (n:=8) (m:=8) rfl E4620CoreAt6485 E4620CoreAt6493)) (Ladder.pair (f:=row) (a:=6501) (b:=6517) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6501) (b:=6509) (n:=8) (m:=8) rfl E4620CoreAt6501 E4620CoreAt6509) (Ladder.pair (f:=row) (a:=6517) (b:=6525) (n:=8) (m:=8) rfl E4620CoreAt6517 E4620CoreAt6525)))) (Ladder.pair (f:=row) (a:=6533) (b:=6589) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=6533) (b:=6557) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6533) (b:=6541) (n:=8) (m:=16) rfl E4620CoreAt6533 (Ladder.pair (f:=row) (a:=6541) (b:=6549) (n:=8) (m:=8) rfl E4620CoreAt6541 E4620CoreAt6549)) (Ladder.pair (f:=row) (a:=6557) (b:=6573) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6557) (b:=6565) (n:=8) (m:=8) rfl E4620CoreAt6557 E4620CoreAt6565) (Ladder.pair (f:=row) (a:=6573) (b:=6581) (n:=8) (m:=8) rfl E4620CoreAt6573 E4620CoreAt6581))) (Ladder.pair (f:=row) (a:=6589) (b:=6613) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=6589) (b:=6597) (n:=8) (m:=16) rfl E4620CoreAt6589 (Ladder.pair (f:=row) (a:=6597) (b:=6605) (n:=8) (m:=8) rfl E4620CoreAt6597 E4620CoreAt6605)) (Ladder.pair (f:=row) (a:=6613) (b:=6629) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=6613) (b:=6621) (n:=8) (m:=8) rfl E4620CoreAt6613 E4620CoreAt6621) (Ladder.pair (f:=row) (a:=6629) (b:=6637) (n:=8) (m:=4) rfl E4620CoreAt6629 E4620CoreAt6637))))))

#print axioms E4620Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
