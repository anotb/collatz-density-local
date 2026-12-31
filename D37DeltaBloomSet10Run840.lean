module
public import D37DeltaBloomSet10Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q10Page840At2363 : Lite.pack q10.test 2363 18 = true := by decide +kernel
theorem q10Page840At2381 : Lite.pack q10.test 2381 18 = true := by decide +kernel
theorem q10Page840At2399 : Lite.pack q10.test 2399 18 = true := by decide +kernel
theorem q10Page840At2417 : Lite.pack q10.test 2417 18 = true := by decide +kernel
theorem q10Page840At2435 : Lite.pack q10.test 2435 18 = true := by decide +kernel
theorem q10Page840At2453 : Lite.pack q10.test 2453 18 = true := by decide +kernel
theorem q10Page840At2471 : Lite.pack q10.test 2471 18 = true := by decide +kernel
theorem q10Page840At2489 : Lite.pack q10.test 2489 18 = true := by decide +kernel
theorem q10Page840At2507 : Lite.pack q10.test 2507 18 = true := by decide +kernel
theorem q10Page840At2525 : Lite.pack q10.test 2525 18 = true := by decide +kernel
theorem q10Page840At2543 : Lite.pack q10.test 2543 18 = true := by decide +kernel
theorem q10Page840At2561 : Lite.pack q10.test 2561 18 = true := by decide +kernel
theorem q10Page840At2579 : Lite.pack q10.test 2579 18 = true := by decide +kernel
theorem q10Page840At2597 : Lite.pack q10.test 2597 18 = true := by decide +kernel
theorem q10Page840At2615 : Lite.pack q10.test 2615 18 = true := by decide +kernel
theorem q10Page840At2633 : Lite.pack q10.test 2633 18 = true := by decide +kernel
theorem q10Page840At2651 : Lite.pack q10.test 2651 18 = true := by decide +kernel
theorem q10Page840At2669 : Lite.pack q10.test 2669 18 = true := by decide +kernel
theorem q10Page840At2687 : Lite.pack q10.test 2687 18 = true := by decide +kernel
theorem q10Page840At2705 : Lite.pack q10.test 2705 18 = true := by decide +kernel
theorem q10Page840At2723 : Lite.pack q10.test 2723 18 = true := by decide +kernel
theorem q10Page840At2741 : Lite.pack q10.test 2741 18 = true := by decide +kernel
theorem q10Page840At2759 : Lite.pack q10.test 2759 18 = true := by decide +kernel
theorem q10Page840At2777 : Lite.pack q10.test 2777 18 = true := by decide +kernel
theorem q10Page840At2795 : Lite.pack q10.test 2795 18 = true := by decide +kernel
theorem q10Page840At2813 : Lite.pack q10.test 2813 18 = true := by decide +kernel
theorem q10Page840At2831 : Lite.pack q10.test 2831 18 = true := by decide +kernel
theorem q10Page840At2849 : Lite.pack q10.test 2849 18 = true := by decide +kernel
theorem q10Page840At2867 : Lite.pack q10.test 2867 18 = true := by decide +kernel
theorem q10Page840At2885 : Lite.pack q10.test 2885 18 = true := by decide +kernel
theorem q10Page840At2903 : Lite.pack q10.test 2903 18 = true := by decide +kernel
theorem q10Page840At2921 : Lite.pack q10.test 2921 18 = true := by decide +kernel
theorem q10Page840At2939 : Lite.pack q10.test 2939 18 = true := by decide +kernel
theorem q10Page840At2957 : Lite.pack q10.test 2957 18 = true := by decide +kernel
theorem q10Page840At2975 : Lite.pack q10.test 2975 18 = true := by decide +kernel
theorem q10Page840At2993 : Lite.pack q10.test 2993 18 = true := by decide +kernel
theorem q10Page840At3011 : Lite.pack q10.test 3011 18 = true := by decide +kernel
theorem q10Page840At3029 : Lite.pack q10.test 3029 18 = true := by decide +kernel
theorem q10Page840At3047 : Lite.pack q10.test 3047 18 = true := by decide +kernel
theorem q10Page840At3065 : Lite.pack q10.test 3065 18 = true := by decide +kernel
theorem q10Page840At3083 : Lite.pack q10.test 3083 18 = true := by decide +kernel
theorem q10Page840At3101 : Lite.pack q10.test 3101 18 = true := by decide +kernel
theorem q10Page840At3119 : Lite.pack q10.test 3119 18 = true := by decide +kernel
theorem q10Page840At3137 : Lite.pack q10.test 3137 18 = true := by decide +kernel
theorem q10Page840At3155 : Lite.pack q10.test 3155 18 = true := by decide +kernel
theorem q10Page840At3173 : Lite.pack q10.test 3173 18 = true := by decide +kernel
theorem q10Page840At3191 : Lite.pack q10.test 3191 12 = true := by decide +kernel

theorem q10Page840 : Lite.pack q10.test 2363 840 = true :=
  (Ladder.pair (f:=q10.test) (a:=2363) (b:=2939) (n:=576) (m:=264) rfl (Ladder.pair (f:=q10.test) (a:=2363) (b:=2651) (n:=288) (m:=288) rfl (Ladder.pair (f:=q10.test) (a:=2363) (b:=2507) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=2363) (b:=2435) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=2363) (b:=2399) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2363) (b:=2381) (n:=18) (m:=18) rfl q10Page840At2363 q10Page840At2381) (Ladder.pair (f:=q10.test) (a:=2399) (b:=2417) (n:=18) (m:=18) rfl q10Page840At2399 q10Page840At2417)) (Ladder.pair (f:=q10.test) (a:=2435) (b:=2471) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2435) (b:=2453) (n:=18) (m:=18) rfl q10Page840At2435 q10Page840At2453) (Ladder.pair (f:=q10.test) (a:=2471) (b:=2489) (n:=18) (m:=18) rfl q10Page840At2471 q10Page840At2489))) (Ladder.pair (f:=q10.test) (a:=2507) (b:=2579) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=2507) (b:=2543) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2507) (b:=2525) (n:=18) (m:=18) rfl q10Page840At2507 q10Page840At2525) (Ladder.pair (f:=q10.test) (a:=2543) (b:=2561) (n:=18) (m:=18) rfl q10Page840At2543 q10Page840At2561)) (Ladder.pair (f:=q10.test) (a:=2579) (b:=2615) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2579) (b:=2597) (n:=18) (m:=18) rfl q10Page840At2579 q10Page840At2597) (Ladder.pair (f:=q10.test) (a:=2615) (b:=2633) (n:=18) (m:=18) rfl q10Page840At2615 q10Page840At2633)))) (Ladder.pair (f:=q10.test) (a:=2651) (b:=2795) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=2651) (b:=2723) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=2651) (b:=2687) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2651) (b:=2669) (n:=18) (m:=18) rfl q10Page840At2651 q10Page840At2669) (Ladder.pair (f:=q10.test) (a:=2687) (b:=2705) (n:=18) (m:=18) rfl q10Page840At2687 q10Page840At2705)) (Ladder.pair (f:=q10.test) (a:=2723) (b:=2759) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2723) (b:=2741) (n:=18) (m:=18) rfl q10Page840At2723 q10Page840At2741) (Ladder.pair (f:=q10.test) (a:=2759) (b:=2777) (n:=18) (m:=18) rfl q10Page840At2759 q10Page840At2777))) (Ladder.pair (f:=q10.test) (a:=2795) (b:=2867) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=2795) (b:=2831) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2795) (b:=2813) (n:=18) (m:=18) rfl q10Page840At2795 q10Page840At2813) (Ladder.pair (f:=q10.test) (a:=2831) (b:=2849) (n:=18) (m:=18) rfl q10Page840At2831 q10Page840At2849)) (Ladder.pair (f:=q10.test) (a:=2867) (b:=2903) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2867) (b:=2885) (n:=18) (m:=18) rfl q10Page840At2867 q10Page840At2885) (Ladder.pair (f:=q10.test) (a:=2903) (b:=2921) (n:=18) (m:=18) rfl q10Page840At2903 q10Page840At2921))))) (Ladder.pair (f:=q10.test) (a:=2939) (b:=3083) (n:=144) (m:=120) rfl (Ladder.pair (f:=q10.test) (a:=2939) (b:=3011) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=2939) (b:=2975) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2939) (b:=2957) (n:=18) (m:=18) rfl q10Page840At2939 q10Page840At2957) (Ladder.pair (f:=q10.test) (a:=2975) (b:=2993) (n:=18) (m:=18) rfl q10Page840At2975 q10Page840At2993)) (Ladder.pair (f:=q10.test) (a:=3011) (b:=3047) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3011) (b:=3029) (n:=18) (m:=18) rfl q10Page840At3011 q10Page840At3029) (Ladder.pair (f:=q10.test) (a:=3047) (b:=3065) (n:=18) (m:=18) rfl q10Page840At3047 q10Page840At3065))) (Ladder.pair (f:=q10.test) (a:=3083) (b:=3155) (n:=72) (m:=48) rfl (Ladder.pair (f:=q10.test) (a:=3083) (b:=3119) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3083) (b:=3101) (n:=18) (m:=18) rfl q10Page840At3083 q10Page840At3101) (Ladder.pair (f:=q10.test) (a:=3119) (b:=3137) (n:=18) (m:=18) rfl q10Page840At3119 q10Page840At3137)) (Ladder.pair (f:=q10.test) (a:=3155) (b:=3191) (n:=36) (m:=12) rfl (Ladder.pair (f:=q10.test) (a:=3155) (b:=3173) (n:=18) (m:=18) rfl q10Page840At3155 q10Page840At3173) q10Page840At3191))))

#print axioms q10Page840

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
