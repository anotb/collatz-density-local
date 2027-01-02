module
public import SpanHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E4620CoreAt6235 : Lite.pack row 6235 8 = true := by decide +kernel
theorem E4620CoreAt6243 : Lite.pack row 6243 8 = true := by decide +kernel
theorem E4620CoreAt6251 : Lite.pack row 6251 8 = true := by decide +kernel
theorem E4620CoreAt6259 : Lite.pack row 6259 8 = true := by decide +kernel
theorem E4620CoreAt6267 : Lite.pack row 6267 8 = true := by decide +kernel
theorem E4620CoreAt6275 : Lite.pack row 6275 8 = true := by decide +kernel
theorem E4620CoreAt6283 : Lite.pack row 6283 8 = true := by decide +kernel
theorem E4620CoreAt6291 : Lite.pack row 6291 8 = true := by decide +kernel
theorem E4620CoreAt6299 : Lite.pack row 6299 8 = true := by decide +kernel
theorem E4620CoreAt6307 : Lite.pack row 6307 8 = true := by decide +kernel
theorem E4620CoreAt6315 : Lite.pack row 6315 8 = true := by decide +kernel
theorem E4620CoreAt6323 : Lite.pack row 6323 8 = true := by decide +kernel
theorem E4620CoreAt6331 : Lite.pack row 6331 8 = true := by decide +kernel
theorem E4620CoreAt6339 : Lite.pack row 6339 8 = true := by decide +kernel
theorem E4620CoreAt6347 : Lite.pack row 6347 8 = true := by decide +kernel
theorem E4620CoreAt6355 : Lite.pack row 6355 8 = true := by decide +kernel
theorem E4620CoreAt6363 : Lite.pack row 6363 8 = true := by decide +kernel
theorem E4620CoreAt6371 : Lite.pack row 6371 8 = true := by decide +kernel
theorem E4620CoreAt6379 : Lite.pack row 6379 8 = true := by decide +kernel
theorem E4620CoreAt6387 : Lite.pack row 6387 8 = true := by decide +kernel
theorem E4620CoreAt6395 : Lite.pack row 6395 8 = true := by decide +kernel
theorem E4620CoreAt6403 : Lite.pack row 6403 8 = true := by decide +kernel
theorem E4620CoreAt6411 : Lite.pack row 6411 8 = true := by decide +kernel
theorem E4620CoreAt6419 : Lite.pack row 6419 8 = true := by decide +kernel
theorem E4620CoreAt6427 : Lite.pack row 6427 8 = true := by decide +kernel
theorem E4620CoreAt6435 : Lite.pack row 6435 8 = true := by decide +kernel
theorem E4620CoreAt6443 : Lite.pack row 6443 8 = true := by decide +kernel
theorem E4620CoreAt6451 : Lite.pack row 6451 8 = true := by decide +kernel
theorem E4620CoreAt6459 : Lite.pack row 6459 8 = true := by decide +kernel
theorem E4620CoreAt6467 : Lite.pack row 6467 8 = true := by decide +kernel
theorem E4620CoreAt6475 : Lite.pack row 6475 8 = true := by decide +kernel
theorem E4620CoreAt6483 : Lite.pack row 6483 8 = true := by decide +kernel
theorem E4620CoreAt6491 : Lite.pack row 6491 8 = true := by decide +kernel
theorem E4620CoreAt6499 : Lite.pack row 6499 8 = true := by decide +kernel
theorem E4620CoreAt6507 : Lite.pack row 6507 8 = true := by decide +kernel
theorem E4620CoreAt6515 : Lite.pack row 6515 8 = true := by decide +kernel
theorem E4620CoreAt6523 : Lite.pack row 6523 8 = true := by decide +kernel
theorem E4620CoreAt6531 : Lite.pack row 6531 8 = true := by decide +kernel
theorem E4620CoreAt6539 : Lite.pack row 6539 8 = true := by decide +kernel
theorem E4620CoreAt6547 : Lite.pack row 6547 8 = true := by decide +kernel
theorem E4620CoreAt6555 : Lite.pack row 6555 8 = true := by decide +kernel
theorem E4620CoreAt6563 : Lite.pack row 6563 8 = true := by decide +kernel
theorem E4620CoreAt6571 : Lite.pack row 6571 8 = true := by decide +kernel
theorem E4620CoreAt6579 : Lite.pack row 6579 8 = true := by decide +kernel
theorem E4620CoreAt6587 : Lite.pack row 6587 8 = true := by decide +kernel
theorem E4620CoreAt6595 : Lite.pack row 6595 8 = true := by decide +kernel
theorem E4620CoreAt6603 : Lite.pack row 6603 8 = true := by decide +kernel
theorem E4620CoreAt6611 : Lite.pack row 6611 8 = true := by decide +kernel
theorem E4620CoreAt6619 : Lite.pack row 6619 8 = true := by decide +kernel
theorem E4620CoreAt6627 : Lite.pack row 6627 8 = true := by decide +kernel
theorem E4620CoreAt6635 : Lite.pack row 6635 8 = true := by decide +kernel
theorem E4620CoreAt6643 : Lite.pack row 6643 8 = true := by decide +kernel
theorem E4620CoreAt6651 : Lite.pack row 6651 4 = true := by decide +kernel

theorem E4620Core : Lite.pack row 6235 420 = true :=
  (Ladder.pair (f:=row) (a:=6235) (b:=6443) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=6235) (b:=6339) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=6235) (b:=6283) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6235) (b:=6259) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6235) (b:=6243) (n:=8) (m:=16) rfl E4620CoreAt6235 (Ladder.pair (f:=row) (a:=6243) (b:=6251) (n:=8) (m:=8) rfl E4620CoreAt6243 E4620CoreAt6251)) (Ladder.pair (f:=row) (a:=6259) (b:=6267) (n:=8) (m:=16) rfl E4620CoreAt6259 (Ladder.pair (f:=row) (a:=6267) (b:=6275) (n:=8) (m:=8) rfl E4620CoreAt6267 E4620CoreAt6275))) (Ladder.pair (f:=row) (a:=6283) (b:=6307) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6283) (b:=6291) (n:=8) (m:=16) rfl E4620CoreAt6283 (Ladder.pair (f:=row) (a:=6291) (b:=6299) (n:=8) (m:=8) rfl E4620CoreAt6291 E4620CoreAt6299)) (Ladder.pair (f:=row) (a:=6307) (b:=6323) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6307) (b:=6315) (n:=8) (m:=8) rfl E4620CoreAt6307 E4620CoreAt6315) (Ladder.pair (f:=row) (a:=6323) (b:=6331) (n:=8) (m:=8) rfl E4620CoreAt6323 E4620CoreAt6331)))) (Ladder.pair (f:=row) (a:=6339) (b:=6387) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6339) (b:=6363) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6339) (b:=6347) (n:=8) (m:=16) rfl E4620CoreAt6339 (Ladder.pair (f:=row) (a:=6347) (b:=6355) (n:=8) (m:=8) rfl E4620CoreAt6347 E4620CoreAt6355)) (Ladder.pair (f:=row) (a:=6363) (b:=6371) (n:=8) (m:=16) rfl E4620CoreAt6363 (Ladder.pair (f:=row) (a:=6371) (b:=6379) (n:=8) (m:=8) rfl E4620CoreAt6371 E4620CoreAt6379))) (Ladder.pair (f:=row) (a:=6387) (b:=6411) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6387) (b:=6395) (n:=8) (m:=16) rfl E4620CoreAt6387 (Ladder.pair (f:=row) (a:=6395) (b:=6403) (n:=8) (m:=8) rfl E4620CoreAt6395 E4620CoreAt6403)) (Ladder.pair (f:=row) (a:=6411) (b:=6427) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6411) (b:=6419) (n:=8) (m:=8) rfl E4620CoreAt6411 E4620CoreAt6419) (Ladder.pair (f:=row) (a:=6427) (b:=6435) (n:=8) (m:=8) rfl E4620CoreAt6427 E4620CoreAt6435))))) (Ladder.pair (f:=row) (a:=6443) (b:=6547) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=6443) (b:=6491) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6443) (b:=6467) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6443) (b:=6451) (n:=8) (m:=16) rfl E4620CoreAt6443 (Ladder.pair (f:=row) (a:=6451) (b:=6459) (n:=8) (m:=8) rfl E4620CoreAt6451 E4620CoreAt6459)) (Ladder.pair (f:=row) (a:=6467) (b:=6475) (n:=8) (m:=16) rfl E4620CoreAt6467 (Ladder.pair (f:=row) (a:=6475) (b:=6483) (n:=8) (m:=8) rfl E4620CoreAt6475 E4620CoreAt6483))) (Ladder.pair (f:=row) (a:=6491) (b:=6515) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6491) (b:=6499) (n:=8) (m:=16) rfl E4620CoreAt6491 (Ladder.pair (f:=row) (a:=6499) (b:=6507) (n:=8) (m:=8) rfl E4620CoreAt6499 E4620CoreAt6507)) (Ladder.pair (f:=row) (a:=6515) (b:=6531) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6515) (b:=6523) (n:=8) (m:=8) rfl E4620CoreAt6515 E4620CoreAt6523) (Ladder.pair (f:=row) (a:=6531) (b:=6539) (n:=8) (m:=8) rfl E4620CoreAt6531 E4620CoreAt6539)))) (Ladder.pair (f:=row) (a:=6547) (b:=6603) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=6547) (b:=6571) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6547) (b:=6555) (n:=8) (m:=16) rfl E4620CoreAt6547 (Ladder.pair (f:=row) (a:=6555) (b:=6563) (n:=8) (m:=8) rfl E4620CoreAt6555 E4620CoreAt6563)) (Ladder.pair (f:=row) (a:=6571) (b:=6587) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6571) (b:=6579) (n:=8) (m:=8) rfl E4620CoreAt6571 E4620CoreAt6579) (Ladder.pair (f:=row) (a:=6587) (b:=6595) (n:=8) (m:=8) rfl E4620CoreAt6587 E4620CoreAt6595))) (Ladder.pair (f:=row) (a:=6603) (b:=6627) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=6603) (b:=6611) (n:=8) (m:=16) rfl E4620CoreAt6603 (Ladder.pair (f:=row) (a:=6611) (b:=6619) (n:=8) (m:=8) rfl E4620CoreAt6611 E4620CoreAt6619)) (Ladder.pair (f:=row) (a:=6627) (b:=6643) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=6627) (b:=6635) (n:=8) (m:=8) rfl E4620CoreAt6627 E4620CoreAt6635) (Ladder.pair (f:=row) (a:=6643) (b:=6651) (n:=8) (m:=4) rfl E4620CoreAt6643 E4620CoreAt6651))))))

#print axioms E4620Core
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
