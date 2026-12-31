module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E3780CoreAt5381 : Lite.pack row 5381 8 = true := by decide +kernel
theorem E3780CoreAt5389 : Lite.pack row 5389 8 = true := by decide +kernel
theorem E3780CoreAt5397 : Lite.pack row 5397 8 = true := by decide +kernel
theorem E3780CoreAt5405 : Lite.pack row 5405 8 = true := by decide +kernel
theorem E3780CoreAt5413 : Lite.pack row 5413 8 = true := by decide +kernel
theorem E3780CoreAt5421 : Lite.pack row 5421 8 = true := by decide +kernel
theorem E3780CoreAt5429 : Lite.pack row 5429 8 = true := by decide +kernel
theorem E3780CoreAt5437 : Lite.pack row 5437 8 = true := by decide +kernel
theorem E3780CoreAt5445 : Lite.pack row 5445 8 = true := by decide +kernel
theorem E3780CoreAt5453 : Lite.pack row 5453 8 = true := by decide +kernel
theorem E3780CoreAt5461 : Lite.pack row 5461 8 = true := by decide +kernel
theorem E3780CoreAt5469 : Lite.pack row 5469 8 = true := by decide +kernel
theorem E3780CoreAt5477 : Lite.pack row 5477 8 = true := by decide +kernel
theorem E3780CoreAt5485 : Lite.pack row 5485 8 = true := by decide +kernel
theorem E3780CoreAt5493 : Lite.pack row 5493 8 = true := by decide +kernel
theorem E3780CoreAt5501 : Lite.pack row 5501 8 = true := by decide +kernel
theorem E3780CoreAt5509 : Lite.pack row 5509 8 = true := by decide +kernel
theorem E3780CoreAt5517 : Lite.pack row 5517 8 = true := by decide +kernel
theorem E3780CoreAt5525 : Lite.pack row 5525 8 = true := by decide +kernel
theorem E3780CoreAt5533 : Lite.pack row 5533 8 = true := by decide +kernel
theorem E3780CoreAt5541 : Lite.pack row 5541 8 = true := by decide +kernel
theorem E3780CoreAt5549 : Lite.pack row 5549 8 = true := by decide +kernel
theorem E3780CoreAt5557 : Lite.pack row 5557 8 = true := by decide +kernel
theorem E3780CoreAt5565 : Lite.pack row 5565 8 = true := by decide +kernel
theorem E3780CoreAt5573 : Lite.pack row 5573 8 = true := by decide +kernel
theorem E3780CoreAt5581 : Lite.pack row 5581 8 = true := by decide +kernel
theorem E3780CoreAt5589 : Lite.pack row 5589 8 = true := by decide +kernel
theorem E3780CoreAt5597 : Lite.pack row 5597 8 = true := by decide +kernel
theorem E3780CoreAt5605 : Lite.pack row 5605 8 = true := by decide +kernel
theorem E3780CoreAt5613 : Lite.pack row 5613 8 = true := by decide +kernel
theorem E3780CoreAt5621 : Lite.pack row 5621 8 = true := by decide +kernel
theorem E3780CoreAt5629 : Lite.pack row 5629 8 = true := by decide +kernel
theorem E3780CoreAt5637 : Lite.pack row 5637 8 = true := by decide +kernel
theorem E3780CoreAt5645 : Lite.pack row 5645 8 = true := by decide +kernel
theorem E3780CoreAt5653 : Lite.pack row 5653 8 = true := by decide +kernel
theorem E3780CoreAt5661 : Lite.pack row 5661 8 = true := by decide +kernel
theorem E3780CoreAt5669 : Lite.pack row 5669 8 = true := by decide +kernel
theorem E3780CoreAt5677 : Lite.pack row 5677 8 = true := by decide +kernel
theorem E3780CoreAt5685 : Lite.pack row 5685 8 = true := by decide +kernel
theorem E3780CoreAt5693 : Lite.pack row 5693 8 = true := by decide +kernel
theorem E3780CoreAt5701 : Lite.pack row 5701 8 = true := by decide +kernel
theorem E3780CoreAt5709 : Lite.pack row 5709 8 = true := by decide +kernel
theorem E3780CoreAt5717 : Lite.pack row 5717 8 = true := by decide +kernel
theorem E3780CoreAt5725 : Lite.pack row 5725 8 = true := by decide +kernel
theorem E3780CoreAt5733 : Lite.pack row 5733 8 = true := by decide +kernel
theorem E3780CoreAt5741 : Lite.pack row 5741 8 = true := by decide +kernel
theorem E3780CoreAt5749 : Lite.pack row 5749 8 = true := by decide +kernel
theorem E3780CoreAt5757 : Lite.pack row 5757 8 = true := by decide +kernel
theorem E3780CoreAt5765 : Lite.pack row 5765 8 = true := by decide +kernel
theorem E3780CoreAt5773 : Lite.pack row 5773 8 = true := by decide +kernel
theorem E3780CoreAt5781 : Lite.pack row 5781 8 = true := by decide +kernel
theorem E3780CoreAt5789 : Lite.pack row 5789 8 = true := by decide +kernel
theorem E3780CoreAt5797 : Lite.pack row 5797 4 = true := by decide +kernel

theorem E3780Core : Lite.pack row 5381 420 = true :=
  (Ladder.pair (f:=row) (a:=5381) (b:=5589) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=5381) (b:=5485) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=5381) (b:=5429) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5381) (b:=5405) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5381) (b:=5389) (n:=8) (m:=16) rfl E3780CoreAt5381 (Ladder.pair (f:=row) (a:=5389) (b:=5397) (n:=8) (m:=8) rfl E3780CoreAt5389 E3780CoreAt5397)) (Ladder.pair (f:=row) (a:=5405) (b:=5413) (n:=8) (m:=16) rfl E3780CoreAt5405 (Ladder.pair (f:=row) (a:=5413) (b:=5421) (n:=8) (m:=8) rfl E3780CoreAt5413 E3780CoreAt5421))) (Ladder.pair (f:=row) (a:=5429) (b:=5453) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5429) (b:=5437) (n:=8) (m:=16) rfl E3780CoreAt5429 (Ladder.pair (f:=row) (a:=5437) (b:=5445) (n:=8) (m:=8) rfl E3780CoreAt5437 E3780CoreAt5445)) (Ladder.pair (f:=row) (a:=5453) (b:=5469) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5453) (b:=5461) (n:=8) (m:=8) rfl E3780CoreAt5453 E3780CoreAt5461) (Ladder.pair (f:=row) (a:=5469) (b:=5477) (n:=8) (m:=8) rfl E3780CoreAt5469 E3780CoreAt5477)))) (Ladder.pair (f:=row) (a:=5485) (b:=5533) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5485) (b:=5509) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5485) (b:=5493) (n:=8) (m:=16) rfl E3780CoreAt5485 (Ladder.pair (f:=row) (a:=5493) (b:=5501) (n:=8) (m:=8) rfl E3780CoreAt5493 E3780CoreAt5501)) (Ladder.pair (f:=row) (a:=5509) (b:=5517) (n:=8) (m:=16) rfl E3780CoreAt5509 (Ladder.pair (f:=row) (a:=5517) (b:=5525) (n:=8) (m:=8) rfl E3780CoreAt5517 E3780CoreAt5525))) (Ladder.pair (f:=row) (a:=5533) (b:=5557) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5533) (b:=5541) (n:=8) (m:=16) rfl E3780CoreAt5533 (Ladder.pair (f:=row) (a:=5541) (b:=5549) (n:=8) (m:=8) rfl E3780CoreAt5541 E3780CoreAt5549)) (Ladder.pair (f:=row) (a:=5557) (b:=5573) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5557) (b:=5565) (n:=8) (m:=8) rfl E3780CoreAt5557 E3780CoreAt5565) (Ladder.pair (f:=row) (a:=5573) (b:=5581) (n:=8) (m:=8) rfl E3780CoreAt5573 E3780CoreAt5581))))) (Ladder.pair (f:=row) (a:=5589) (b:=5693) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=5589) (b:=5637) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5589) (b:=5613) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5589) (b:=5597) (n:=8) (m:=16) rfl E3780CoreAt5589 (Ladder.pair (f:=row) (a:=5597) (b:=5605) (n:=8) (m:=8) rfl E3780CoreAt5597 E3780CoreAt5605)) (Ladder.pair (f:=row) (a:=5613) (b:=5621) (n:=8) (m:=16) rfl E3780CoreAt5613 (Ladder.pair (f:=row) (a:=5621) (b:=5629) (n:=8) (m:=8) rfl E3780CoreAt5621 E3780CoreAt5629))) (Ladder.pair (f:=row) (a:=5637) (b:=5661) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5637) (b:=5645) (n:=8) (m:=16) rfl E3780CoreAt5637 (Ladder.pair (f:=row) (a:=5645) (b:=5653) (n:=8) (m:=8) rfl E3780CoreAt5645 E3780CoreAt5653)) (Ladder.pair (f:=row) (a:=5661) (b:=5677) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5661) (b:=5669) (n:=8) (m:=8) rfl E3780CoreAt5661 E3780CoreAt5669) (Ladder.pair (f:=row) (a:=5677) (b:=5685) (n:=8) (m:=8) rfl E3780CoreAt5677 E3780CoreAt5685)))) (Ladder.pair (f:=row) (a:=5693) (b:=5749) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=5693) (b:=5717) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5693) (b:=5701) (n:=8) (m:=16) rfl E3780CoreAt5693 (Ladder.pair (f:=row) (a:=5701) (b:=5709) (n:=8) (m:=8) rfl E3780CoreAt5701 E3780CoreAt5709)) (Ladder.pair (f:=row) (a:=5717) (b:=5733) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5717) (b:=5725) (n:=8) (m:=8) rfl E3780CoreAt5717 E3780CoreAt5725) (Ladder.pair (f:=row) (a:=5733) (b:=5741) (n:=8) (m:=8) rfl E3780CoreAt5733 E3780CoreAt5741))) (Ladder.pair (f:=row) (a:=5749) (b:=5773) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=5749) (b:=5757) (n:=8) (m:=16) rfl E3780CoreAt5749 (Ladder.pair (f:=row) (a:=5757) (b:=5765) (n:=8) (m:=8) rfl E3780CoreAt5757 E3780CoreAt5765)) (Ladder.pair (f:=row) (a:=5773) (b:=5789) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=5773) (b:=5781) (n:=8) (m:=8) rfl E3780CoreAt5773 E3780CoreAt5781) (Ladder.pair (f:=row) (a:=5789) (b:=5797) (n:=8) (m:=4) rfl E3780CoreAt5789 E3780CoreAt5797))))))

#print axioms E3780Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
