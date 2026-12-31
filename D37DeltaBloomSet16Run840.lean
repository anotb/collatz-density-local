module
public import D37DeltaBloomSet16Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q16Page840At2194 : Lite.pack q16.test 2194 18 = true := by decide +kernel
theorem q16Page840At2212 : Lite.pack q16.test 2212 18 = true := by decide +kernel
theorem q16Page840At2230 : Lite.pack q16.test 2230 18 = true := by decide +kernel
theorem q16Page840At2248 : Lite.pack q16.test 2248 18 = true := by decide +kernel
theorem q16Page840At2266 : Lite.pack q16.test 2266 18 = true := by decide +kernel
theorem q16Page840At2284 : Lite.pack q16.test 2284 18 = true := by decide +kernel
theorem q16Page840At2302 : Lite.pack q16.test 2302 18 = true := by decide +kernel
theorem q16Page840At2320 : Lite.pack q16.test 2320 18 = true := by decide +kernel
theorem q16Page840At2338 : Lite.pack q16.test 2338 18 = true := by decide +kernel
theorem q16Page840At2356 : Lite.pack q16.test 2356 18 = true := by decide +kernel
theorem q16Page840At2374 : Lite.pack q16.test 2374 18 = true := by decide +kernel
theorem q16Page840At2392 : Lite.pack q16.test 2392 18 = true := by decide +kernel
theorem q16Page840At2410 : Lite.pack q16.test 2410 18 = true := by decide +kernel
theorem q16Page840At2428 : Lite.pack q16.test 2428 18 = true := by decide +kernel
theorem q16Page840At2446 : Lite.pack q16.test 2446 18 = true := by decide +kernel
theorem q16Page840At2464 : Lite.pack q16.test 2464 18 = true := by decide +kernel
theorem q16Page840At2482 : Lite.pack q16.test 2482 18 = true := by decide +kernel
theorem q16Page840At2500 : Lite.pack q16.test 2500 18 = true := by decide +kernel
theorem q16Page840At2518 : Lite.pack q16.test 2518 18 = true := by decide +kernel
theorem q16Page840At2536 : Lite.pack q16.test 2536 18 = true := by decide +kernel
theorem q16Page840At2554 : Lite.pack q16.test 2554 18 = true := by decide +kernel
theorem q16Page840At2572 : Lite.pack q16.test 2572 18 = true := by decide +kernel
theorem q16Page840At2590 : Lite.pack q16.test 2590 18 = true := by decide +kernel
theorem q16Page840At2608 : Lite.pack q16.test 2608 18 = true := by decide +kernel
theorem q16Page840At2626 : Lite.pack q16.test 2626 18 = true := by decide +kernel
theorem q16Page840At2644 : Lite.pack q16.test 2644 18 = true := by decide +kernel
theorem q16Page840At2662 : Lite.pack q16.test 2662 18 = true := by decide +kernel
theorem q16Page840At2680 : Lite.pack q16.test 2680 18 = true := by decide +kernel
theorem q16Page840At2698 : Lite.pack q16.test 2698 18 = true := by decide +kernel
theorem q16Page840At2716 : Lite.pack q16.test 2716 18 = true := by decide +kernel
theorem q16Page840At2734 : Lite.pack q16.test 2734 18 = true := by decide +kernel
theorem q16Page840At2752 : Lite.pack q16.test 2752 18 = true := by decide +kernel
theorem q16Page840At2770 : Lite.pack q16.test 2770 18 = true := by decide +kernel
theorem q16Page840At2788 : Lite.pack q16.test 2788 18 = true := by decide +kernel
theorem q16Page840At2806 : Lite.pack q16.test 2806 18 = true := by decide +kernel
theorem q16Page840At2824 : Lite.pack q16.test 2824 18 = true := by decide +kernel
theorem q16Page840At2842 : Lite.pack q16.test 2842 18 = true := by decide +kernel
theorem q16Page840At2860 : Lite.pack q16.test 2860 18 = true := by decide +kernel
theorem q16Page840At2878 : Lite.pack q16.test 2878 18 = true := by decide +kernel
theorem q16Page840At2896 : Lite.pack q16.test 2896 18 = true := by decide +kernel
theorem q16Page840At2914 : Lite.pack q16.test 2914 18 = true := by decide +kernel
theorem q16Page840At2932 : Lite.pack q16.test 2932 18 = true := by decide +kernel
theorem q16Page840At2950 : Lite.pack q16.test 2950 18 = true := by decide +kernel
theorem q16Page840At2968 : Lite.pack q16.test 2968 18 = true := by decide +kernel
theorem q16Page840At2986 : Lite.pack q16.test 2986 18 = true := by decide +kernel
theorem q16Page840At3004 : Lite.pack q16.test 3004 18 = true := by decide +kernel
theorem q16Page840At3022 : Lite.pack q16.test 3022 12 = true := by decide +kernel

theorem q16Page840 : Lite.pack q16.test 2194 840 = true :=
  (Ladder.pair (f:=q16.test) (a:=2194) (b:=2770) (n:=576) (m:=264) rfl (Ladder.pair (f:=q16.test) (a:=2194) (b:=2482) (n:=288) (m:=288) rfl (Ladder.pair (f:=q16.test) (a:=2194) (b:=2338) (n:=144) (m:=144) rfl (Ladder.pair (f:=q16.test) (a:=2194) (b:=2266) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=2194) (b:=2230) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2194) (b:=2212) (n:=18) (m:=18) rfl q16Page840At2194 q16Page840At2212) (Ladder.pair (f:=q16.test) (a:=2230) (b:=2248) (n:=18) (m:=18) rfl q16Page840At2230 q16Page840At2248)) (Ladder.pair (f:=q16.test) (a:=2266) (b:=2302) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2266) (b:=2284) (n:=18) (m:=18) rfl q16Page840At2266 q16Page840At2284) (Ladder.pair (f:=q16.test) (a:=2302) (b:=2320) (n:=18) (m:=18) rfl q16Page840At2302 q16Page840At2320))) (Ladder.pair (f:=q16.test) (a:=2338) (b:=2410) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=2338) (b:=2374) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2338) (b:=2356) (n:=18) (m:=18) rfl q16Page840At2338 q16Page840At2356) (Ladder.pair (f:=q16.test) (a:=2374) (b:=2392) (n:=18) (m:=18) rfl q16Page840At2374 q16Page840At2392)) (Ladder.pair (f:=q16.test) (a:=2410) (b:=2446) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2410) (b:=2428) (n:=18) (m:=18) rfl q16Page840At2410 q16Page840At2428) (Ladder.pair (f:=q16.test) (a:=2446) (b:=2464) (n:=18) (m:=18) rfl q16Page840At2446 q16Page840At2464)))) (Ladder.pair (f:=q16.test) (a:=2482) (b:=2626) (n:=144) (m:=144) rfl (Ladder.pair (f:=q16.test) (a:=2482) (b:=2554) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=2482) (b:=2518) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2482) (b:=2500) (n:=18) (m:=18) rfl q16Page840At2482 q16Page840At2500) (Ladder.pair (f:=q16.test) (a:=2518) (b:=2536) (n:=18) (m:=18) rfl q16Page840At2518 q16Page840At2536)) (Ladder.pair (f:=q16.test) (a:=2554) (b:=2590) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2554) (b:=2572) (n:=18) (m:=18) rfl q16Page840At2554 q16Page840At2572) (Ladder.pair (f:=q16.test) (a:=2590) (b:=2608) (n:=18) (m:=18) rfl q16Page840At2590 q16Page840At2608))) (Ladder.pair (f:=q16.test) (a:=2626) (b:=2698) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=2626) (b:=2662) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2626) (b:=2644) (n:=18) (m:=18) rfl q16Page840At2626 q16Page840At2644) (Ladder.pair (f:=q16.test) (a:=2662) (b:=2680) (n:=18) (m:=18) rfl q16Page840At2662 q16Page840At2680)) (Ladder.pair (f:=q16.test) (a:=2698) (b:=2734) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2698) (b:=2716) (n:=18) (m:=18) rfl q16Page840At2698 q16Page840At2716) (Ladder.pair (f:=q16.test) (a:=2734) (b:=2752) (n:=18) (m:=18) rfl q16Page840At2734 q16Page840At2752))))) (Ladder.pair (f:=q16.test) (a:=2770) (b:=2914) (n:=144) (m:=120) rfl (Ladder.pair (f:=q16.test) (a:=2770) (b:=2842) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=2770) (b:=2806) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2770) (b:=2788) (n:=18) (m:=18) rfl q16Page840At2770 q16Page840At2788) (Ladder.pair (f:=q16.test) (a:=2806) (b:=2824) (n:=18) (m:=18) rfl q16Page840At2806 q16Page840At2824)) (Ladder.pair (f:=q16.test) (a:=2842) (b:=2878) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2842) (b:=2860) (n:=18) (m:=18) rfl q16Page840At2842 q16Page840At2860) (Ladder.pair (f:=q16.test) (a:=2878) (b:=2896) (n:=18) (m:=18) rfl q16Page840At2878 q16Page840At2896))) (Ladder.pair (f:=q16.test) (a:=2914) (b:=2986) (n:=72) (m:=48) rfl (Ladder.pair (f:=q16.test) (a:=2914) (b:=2950) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2914) (b:=2932) (n:=18) (m:=18) rfl q16Page840At2914 q16Page840At2932) (Ladder.pair (f:=q16.test) (a:=2950) (b:=2968) (n:=18) (m:=18) rfl q16Page840At2950 q16Page840At2968)) (Ladder.pair (f:=q16.test) (a:=2986) (b:=3022) (n:=36) (m:=12) rfl (Ladder.pair (f:=q16.test) (a:=2986) (b:=3004) (n:=18) (m:=18) rfl q16Page840At2986 q16Page840At3004) q16Page840At3022))))

#print axioms q16Page840

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
