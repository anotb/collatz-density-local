module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E840CoreAt2441 : Lite.pack row 2441 8 = true := by decide +kernel
theorem E840CoreAt2449 : Lite.pack row 2449 8 = true := by decide +kernel
theorem E840CoreAt2457 : Lite.pack row 2457 8 = true := by decide +kernel
theorem E840CoreAt2465 : Lite.pack row 2465 8 = true := by decide +kernel
theorem E840CoreAt2473 : Lite.pack row 2473 8 = true := by decide +kernel
theorem E840CoreAt2481 : Lite.pack row 2481 8 = true := by decide +kernel
theorem E840CoreAt2489 : Lite.pack row 2489 8 = true := by decide +kernel
theorem E840CoreAt2497 : Lite.pack row 2497 8 = true := by decide +kernel
theorem E840CoreAt2505 : Lite.pack row 2505 8 = true := by decide +kernel
theorem E840CoreAt2513 : Lite.pack row 2513 8 = true := by decide +kernel
theorem E840CoreAt2521 : Lite.pack row 2521 8 = true := by decide +kernel
theorem E840CoreAt2529 : Lite.pack row 2529 8 = true := by decide +kernel
theorem E840CoreAt2537 : Lite.pack row 2537 8 = true := by decide +kernel
theorem E840CoreAt2545 : Lite.pack row 2545 8 = true := by decide +kernel
theorem E840CoreAt2553 : Lite.pack row 2553 8 = true := by decide +kernel
theorem E840CoreAt2561 : Lite.pack row 2561 8 = true := by decide +kernel
theorem E840CoreAt2569 : Lite.pack row 2569 8 = true := by decide +kernel
theorem E840CoreAt2577 : Lite.pack row 2577 8 = true := by decide +kernel
theorem E840CoreAt2585 : Lite.pack row 2585 8 = true := by decide +kernel
theorem E840CoreAt2593 : Lite.pack row 2593 8 = true := by decide +kernel
theorem E840CoreAt2601 : Lite.pack row 2601 8 = true := by decide +kernel
theorem E840CoreAt2609 : Lite.pack row 2609 8 = true := by decide +kernel
theorem E840CoreAt2617 : Lite.pack row 2617 8 = true := by decide +kernel
theorem E840CoreAt2625 : Lite.pack row 2625 8 = true := by decide +kernel
theorem E840CoreAt2633 : Lite.pack row 2633 8 = true := by decide +kernel
theorem E840CoreAt2641 : Lite.pack row 2641 8 = true := by decide +kernel
theorem E840CoreAt2649 : Lite.pack row 2649 8 = true := by decide +kernel
theorem E840CoreAt2657 : Lite.pack row 2657 8 = true := by decide +kernel
theorem E840CoreAt2665 : Lite.pack row 2665 8 = true := by decide +kernel
theorem E840CoreAt2673 : Lite.pack row 2673 8 = true := by decide +kernel
theorem E840CoreAt2681 : Lite.pack row 2681 8 = true := by decide +kernel
theorem E840CoreAt2689 : Lite.pack row 2689 8 = true := by decide +kernel
theorem E840CoreAt2697 : Lite.pack row 2697 8 = true := by decide +kernel
theorem E840CoreAt2705 : Lite.pack row 2705 8 = true := by decide +kernel
theorem E840CoreAt2713 : Lite.pack row 2713 8 = true := by decide +kernel
theorem E840CoreAt2721 : Lite.pack row 2721 8 = true := by decide +kernel
theorem E840CoreAt2729 : Lite.pack row 2729 8 = true := by decide +kernel
theorem E840CoreAt2737 : Lite.pack row 2737 8 = true := by decide +kernel
theorem E840CoreAt2745 : Lite.pack row 2745 8 = true := by decide +kernel
theorem E840CoreAt2753 : Lite.pack row 2753 8 = true := by decide +kernel
theorem E840CoreAt2761 : Lite.pack row 2761 8 = true := by decide +kernel
theorem E840CoreAt2769 : Lite.pack row 2769 8 = true := by decide +kernel
theorem E840CoreAt2777 : Lite.pack row 2777 8 = true := by decide +kernel
theorem E840CoreAt2785 : Lite.pack row 2785 8 = true := by decide +kernel
theorem E840CoreAt2793 : Lite.pack row 2793 8 = true := by decide +kernel
theorem E840CoreAt2801 : Lite.pack row 2801 8 = true := by decide +kernel
theorem E840CoreAt2809 : Lite.pack row 2809 8 = true := by decide +kernel
theorem E840CoreAt2817 : Lite.pack row 2817 8 = true := by decide +kernel
theorem E840CoreAt2825 : Lite.pack row 2825 8 = true := by decide +kernel
theorem E840CoreAt2833 : Lite.pack row 2833 8 = true := by decide +kernel
theorem E840CoreAt2841 : Lite.pack row 2841 8 = true := by decide +kernel
theorem E840CoreAt2849 : Lite.pack row 2849 8 = true := by decide +kernel
theorem E840CoreAt2857 : Lite.pack row 2857 4 = true := by decide +kernel

theorem E840Core : Lite.pack row 2441 420 = true :=
  (Ladder.pair (f:=row) (a:=2441) (b:=2649) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=2441) (b:=2545) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=2441) (b:=2489) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2441) (b:=2465) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2441) (b:=2449) (n:=8) (m:=16) rfl E840CoreAt2441 (Ladder.pair (f:=row) (a:=2449) (b:=2457) (n:=8) (m:=8) rfl E840CoreAt2449 E840CoreAt2457)) (Ladder.pair (f:=row) (a:=2465) (b:=2473) (n:=8) (m:=16) rfl E840CoreAt2465 (Ladder.pair (f:=row) (a:=2473) (b:=2481) (n:=8) (m:=8) rfl E840CoreAt2473 E840CoreAt2481))) (Ladder.pair (f:=row) (a:=2489) (b:=2513) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2489) (b:=2497) (n:=8) (m:=16) rfl E840CoreAt2489 (Ladder.pair (f:=row) (a:=2497) (b:=2505) (n:=8) (m:=8) rfl E840CoreAt2497 E840CoreAt2505)) (Ladder.pair (f:=row) (a:=2513) (b:=2529) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2513) (b:=2521) (n:=8) (m:=8) rfl E840CoreAt2513 E840CoreAt2521) (Ladder.pair (f:=row) (a:=2529) (b:=2537) (n:=8) (m:=8) rfl E840CoreAt2529 E840CoreAt2537)))) (Ladder.pair (f:=row) (a:=2545) (b:=2593) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2545) (b:=2569) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2545) (b:=2553) (n:=8) (m:=16) rfl E840CoreAt2545 (Ladder.pair (f:=row) (a:=2553) (b:=2561) (n:=8) (m:=8) rfl E840CoreAt2553 E840CoreAt2561)) (Ladder.pair (f:=row) (a:=2569) (b:=2577) (n:=8) (m:=16) rfl E840CoreAt2569 (Ladder.pair (f:=row) (a:=2577) (b:=2585) (n:=8) (m:=8) rfl E840CoreAt2577 E840CoreAt2585))) (Ladder.pair (f:=row) (a:=2593) (b:=2617) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2593) (b:=2601) (n:=8) (m:=16) rfl E840CoreAt2593 (Ladder.pair (f:=row) (a:=2601) (b:=2609) (n:=8) (m:=8) rfl E840CoreAt2601 E840CoreAt2609)) (Ladder.pair (f:=row) (a:=2617) (b:=2633) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2617) (b:=2625) (n:=8) (m:=8) rfl E840CoreAt2617 E840CoreAt2625) (Ladder.pair (f:=row) (a:=2633) (b:=2641) (n:=8) (m:=8) rfl E840CoreAt2633 E840CoreAt2641))))) (Ladder.pair (f:=row) (a:=2649) (b:=2753) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=2649) (b:=2697) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2649) (b:=2673) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2649) (b:=2657) (n:=8) (m:=16) rfl E840CoreAt2649 (Ladder.pair (f:=row) (a:=2657) (b:=2665) (n:=8) (m:=8) rfl E840CoreAt2657 E840CoreAt2665)) (Ladder.pair (f:=row) (a:=2673) (b:=2681) (n:=8) (m:=16) rfl E840CoreAt2673 (Ladder.pair (f:=row) (a:=2681) (b:=2689) (n:=8) (m:=8) rfl E840CoreAt2681 E840CoreAt2689))) (Ladder.pair (f:=row) (a:=2697) (b:=2721) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2697) (b:=2705) (n:=8) (m:=16) rfl E840CoreAt2697 (Ladder.pair (f:=row) (a:=2705) (b:=2713) (n:=8) (m:=8) rfl E840CoreAt2705 E840CoreAt2713)) (Ladder.pair (f:=row) (a:=2721) (b:=2737) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2721) (b:=2729) (n:=8) (m:=8) rfl E840CoreAt2721 E840CoreAt2729) (Ladder.pair (f:=row) (a:=2737) (b:=2745) (n:=8) (m:=8) rfl E840CoreAt2737 E840CoreAt2745)))) (Ladder.pair (f:=row) (a:=2753) (b:=2809) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=2753) (b:=2777) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2753) (b:=2761) (n:=8) (m:=16) rfl E840CoreAt2753 (Ladder.pair (f:=row) (a:=2761) (b:=2769) (n:=8) (m:=8) rfl E840CoreAt2761 E840CoreAt2769)) (Ladder.pair (f:=row) (a:=2777) (b:=2793) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2777) (b:=2785) (n:=8) (m:=8) rfl E840CoreAt2777 E840CoreAt2785) (Ladder.pair (f:=row) (a:=2793) (b:=2801) (n:=8) (m:=8) rfl E840CoreAt2793 E840CoreAt2801))) (Ladder.pair (f:=row) (a:=2809) (b:=2833) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=2809) (b:=2817) (n:=8) (m:=16) rfl E840CoreAt2809 (Ladder.pair (f:=row) (a:=2817) (b:=2825) (n:=8) (m:=8) rfl E840CoreAt2817 E840CoreAt2825)) (Ladder.pair (f:=row) (a:=2833) (b:=2849) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=2833) (b:=2841) (n:=8) (m:=8) rfl E840CoreAt2833 E840CoreAt2841) (Ladder.pair (f:=row) (a:=2849) (b:=2857) (n:=8) (m:=4) rfl E840CoreAt2849 E840CoreAt2857))))))

#print axioms E840Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
