module
public import SpanHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E840CoreAt2455 : Lite.pack row 2455 8 = true := by decide +kernel
theorem E840CoreAt2463 : Lite.pack row 2463 8 = true := by decide +kernel
theorem E840CoreAt2471 : Lite.pack row 2471 8 = true := by decide +kernel
theorem E840CoreAt2479 : Lite.pack row 2479 8 = true := by decide +kernel
theorem E840CoreAt2487 : Lite.pack row 2487 8 = true := by decide +kernel
theorem E840CoreAt2495 : Lite.pack row 2495 8 = true := by decide +kernel
theorem E840CoreAt2503 : Lite.pack row 2503 8 = true := by decide +kernel
theorem E840CoreAt2511 : Lite.pack row 2511 8 = true := by decide +kernel
theorem E840CoreAt2519 : Lite.pack row 2519 8 = true := by decide +kernel
theorem E840CoreAt2527 : Lite.pack row 2527 8 = true := by decide +kernel
theorem E840CoreAt2535 : Lite.pack row 2535 8 = true := by decide +kernel
theorem E840CoreAt2543 : Lite.pack row 2543 8 = true := by decide +kernel
theorem E840CoreAt2551 : Lite.pack row 2551 8 = true := by decide +kernel
theorem E840CoreAt2559 : Lite.pack row 2559 8 = true := by decide +kernel
theorem E840CoreAt2567 : Lite.pack row 2567 8 = true := by decide +kernel
theorem E840CoreAt2575 : Lite.pack row 2575 8 = true := by decide +kernel
theorem E840CoreAt2583 : Lite.pack row 2583 8 = true := by decide +kernel
theorem E840CoreAt2591 : Lite.pack row 2591 8 = true := by decide +kernel
theorem E840CoreAt2599 : Lite.pack row 2599 8 = true := by decide +kernel
theorem E840CoreAt2607 : Lite.pack row 2607 8 = true := by decide +kernel
theorem E840CoreAt2615 : Lite.pack row 2615 8 = true := by decide +kernel
theorem E840CoreAt2623 : Lite.pack row 2623 8 = true := by decide +kernel
theorem E840CoreAt2631 : Lite.pack row 2631 8 = true := by decide +kernel
theorem E840CoreAt2639 : Lite.pack row 2639 8 = true := by decide +kernel
theorem E840CoreAt2647 : Lite.pack row 2647 8 = true := by decide +kernel
theorem E840CoreAt2655 : Lite.pack row 2655 8 = true := by decide +kernel
theorem E840CoreAt2663 : Lite.pack row 2663 8 = true := by decide +kernel
theorem E840CoreAt2671 : Lite.pack row 2671 8 = true := by decide +kernel
theorem E840CoreAt2679 : Lite.pack row 2679 8 = true := by decide +kernel
theorem E840CoreAt2687 : Lite.pack row 2687 8 = true := by decide +kernel
theorem E840CoreAt2695 : Lite.pack row 2695 8 = true := by decide +kernel
theorem E840CoreAt2703 : Lite.pack row 2703 8 = true := by decide +kernel
theorem E840CoreAt2711 : Lite.pack row 2711 8 = true := by decide +kernel
theorem E840CoreAt2719 : Lite.pack row 2719 8 = true := by decide +kernel
theorem E840CoreAt2727 : Lite.pack row 2727 8 = true := by decide +kernel
theorem E840CoreAt2735 : Lite.pack row 2735 8 = true := by decide +kernel
theorem E840CoreAt2743 : Lite.pack row 2743 8 = true := by decide +kernel
theorem E840CoreAt2751 : Lite.pack row 2751 8 = true := by decide +kernel
theorem E840CoreAt2759 : Lite.pack row 2759 8 = true := by decide +kernel
theorem E840CoreAt2767 : Lite.pack row 2767 8 = true := by decide +kernel
theorem E840CoreAt2775 : Lite.pack row 2775 8 = true := by decide +kernel
theorem E840CoreAt2783 : Lite.pack row 2783 8 = true := by decide +kernel
theorem E840CoreAt2791 : Lite.pack row 2791 8 = true := by decide +kernel
theorem E840CoreAt2799 : Lite.pack row 2799 8 = true := by decide +kernel
theorem E840CoreAt2807 : Lite.pack row 2807 8 = true := by decide +kernel
theorem E840CoreAt2815 : Lite.pack row 2815 8 = true := by decide +kernel
theorem E840CoreAt2823 : Lite.pack row 2823 8 = true := by decide +kernel
theorem E840CoreAt2831 : Lite.pack row 2831 8 = true := by decide +kernel
theorem E840CoreAt2839 : Lite.pack row 2839 8 = true := by decide +kernel
theorem E840CoreAt2847 : Lite.pack row 2847 8 = true := by decide +kernel
theorem E840CoreAt2855 : Lite.pack row 2855 8 = true := by decide +kernel
theorem E840CoreAt2863 : Lite.pack row 2863 8 = true := by decide +kernel
theorem E840CoreAt2871 : Lite.pack row 2871 4 = true := by decide +kernel

theorem E840Core : Lite.pack row 2455 420 = true :=
  (Ladder.pair (f:=row) (a:=2455) (b:=2663) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=2455) (b:=2559) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=2455) (b:=2503) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2455) (b:=2479) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2455) (b:=2463) (n:=8) (m:=16) rfl E840CoreAt2455 (Ladder.pair (f:=row) (a:=2463) (b:=2471) (n:=8) (m:=8) rfl E840CoreAt2463 E840CoreAt2471)) (Ladder.pair (f:=row) (a:=2479) (b:=2487) (n:=8) (m:=16) rfl E840CoreAt2479 (Ladder.pair (f:=row) (a:=2487) (b:=2495) (n:=8) (m:=8) rfl E840CoreAt2487 E840CoreAt2495))) (Ladder.pair (f:=row) (a:=2503) (b:=2527) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2503) (b:=2511) (n:=8) (m:=16) rfl E840CoreAt2503 (Ladder.pair (f:=row) (a:=2511) (b:=2519) (n:=8) (m:=8) rfl E840CoreAt2511 E840CoreAt2519)) (Ladder.pair (f:=row) (a:=2527) (b:=2543) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2527) (b:=2535) (n:=8) (m:=8) rfl E840CoreAt2527 E840CoreAt2535) (Ladder.pair (f:=row) (a:=2543) (b:=2551) (n:=8) (m:=8) rfl E840CoreAt2543 E840CoreAt2551)))) (Ladder.pair (f:=row) (a:=2559) (b:=2607) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2559) (b:=2583) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2559) (b:=2567) (n:=8) (m:=16) rfl E840CoreAt2559 (Ladder.pair (f:=row) (a:=2567) (b:=2575) (n:=8) (m:=8) rfl E840CoreAt2567 E840CoreAt2575)) (Ladder.pair (f:=row) (a:=2583) (b:=2591) (n:=8) (m:=16) rfl E840CoreAt2583 (Ladder.pair (f:=row) (a:=2591) (b:=2599) (n:=8) (m:=8) rfl E840CoreAt2591 E840CoreAt2599))) (Ladder.pair (f:=row) (a:=2607) (b:=2631) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2607) (b:=2615) (n:=8) (m:=16) rfl E840CoreAt2607 (Ladder.pair (f:=row) (a:=2615) (b:=2623) (n:=8) (m:=8) rfl E840CoreAt2615 E840CoreAt2623)) (Ladder.pair (f:=row) (a:=2631) (b:=2647) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2631) (b:=2639) (n:=8) (m:=8) rfl E840CoreAt2631 E840CoreAt2639) (Ladder.pair (f:=row) (a:=2647) (b:=2655) (n:=8) (m:=8) rfl E840CoreAt2647 E840CoreAt2655))))) (Ladder.pair (f:=row) (a:=2663) (b:=2767) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=2663) (b:=2711) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2663) (b:=2687) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2663) (b:=2671) (n:=8) (m:=16) rfl E840CoreAt2663 (Ladder.pair (f:=row) (a:=2671) (b:=2679) (n:=8) (m:=8) rfl E840CoreAt2671 E840CoreAt2679)) (Ladder.pair (f:=row) (a:=2687) (b:=2695) (n:=8) (m:=16) rfl E840CoreAt2687 (Ladder.pair (f:=row) (a:=2695) (b:=2703) (n:=8) (m:=8) rfl E840CoreAt2695 E840CoreAt2703))) (Ladder.pair (f:=row) (a:=2711) (b:=2735) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2711) (b:=2719) (n:=8) (m:=16) rfl E840CoreAt2711 (Ladder.pair (f:=row) (a:=2719) (b:=2727) (n:=8) (m:=8) rfl E840CoreAt2719 E840CoreAt2727)) (Ladder.pair (f:=row) (a:=2735) (b:=2751) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2735) (b:=2743) (n:=8) (m:=8) rfl E840CoreAt2735 E840CoreAt2743) (Ladder.pair (f:=row) (a:=2751) (b:=2759) (n:=8) (m:=8) rfl E840CoreAt2751 E840CoreAt2759)))) (Ladder.pair (f:=row) (a:=2767) (b:=2823) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=2767) (b:=2791) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2767) (b:=2775) (n:=8) (m:=16) rfl E840CoreAt2767 (Ladder.pair (f:=row) (a:=2775) (b:=2783) (n:=8) (m:=8) rfl E840CoreAt2775 E840CoreAt2783)) (Ladder.pair (f:=row) (a:=2791) (b:=2807) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2791) (b:=2799) (n:=8) (m:=8) rfl E840CoreAt2791 E840CoreAt2799) (Ladder.pair (f:=row) (a:=2807) (b:=2815) (n:=8) (m:=8) rfl E840CoreAt2807 E840CoreAt2815))) (Ladder.pair (f:=row) (a:=2823) (b:=2847) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=2823) (b:=2831) (n:=8) (m:=16) rfl E840CoreAt2823 (Ladder.pair (f:=row) (a:=2831) (b:=2839) (n:=8) (m:=8) rfl E840CoreAt2831 E840CoreAt2839)) (Ladder.pair (f:=row) (a:=2847) (b:=2863) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=2847) (b:=2855) (n:=8) (m:=8) rfl E840CoreAt2847 E840CoreAt2855) (Ladder.pair (f:=row) (a:=2863) (b:=2871) (n:=8) (m:=4) rfl E840CoreAt2863 E840CoreAt2871))))))

#print axioms E840Core
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
