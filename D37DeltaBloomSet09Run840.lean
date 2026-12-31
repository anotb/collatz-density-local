module
public import D37DeltaBloomSet09Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q09Page840At2409 : Lite.pack q09.test 2409 18 = true := by decide +kernel
theorem q09Page840At2427 : Lite.pack q09.test 2427 18 = true := by decide +kernel
theorem q09Page840At2445 : Lite.pack q09.test 2445 18 = true := by decide +kernel
theorem q09Page840At2463 : Lite.pack q09.test 2463 18 = true := by decide +kernel
theorem q09Page840At2481 : Lite.pack q09.test 2481 18 = true := by decide +kernel
theorem q09Page840At2499 : Lite.pack q09.test 2499 18 = true := by decide +kernel
theorem q09Page840At2517 : Lite.pack q09.test 2517 18 = true := by decide +kernel
theorem q09Page840At2535 : Lite.pack q09.test 2535 18 = true := by decide +kernel
theorem q09Page840At2553 : Lite.pack q09.test 2553 18 = true := by decide +kernel
theorem q09Page840At2571 : Lite.pack q09.test 2571 18 = true := by decide +kernel
theorem q09Page840At2589 : Lite.pack q09.test 2589 18 = true := by decide +kernel
theorem q09Page840At2607 : Lite.pack q09.test 2607 18 = true := by decide +kernel
theorem q09Page840At2625 : Lite.pack q09.test 2625 18 = true := by decide +kernel
theorem q09Page840At2643 : Lite.pack q09.test 2643 18 = true := by decide +kernel
theorem q09Page840At2661 : Lite.pack q09.test 2661 18 = true := by decide +kernel
theorem q09Page840At2679 : Lite.pack q09.test 2679 18 = true := by decide +kernel
theorem q09Page840At2697 : Lite.pack q09.test 2697 18 = true := by decide +kernel
theorem q09Page840At2715 : Lite.pack q09.test 2715 18 = true := by decide +kernel
theorem q09Page840At2733 : Lite.pack q09.test 2733 18 = true := by decide +kernel
theorem q09Page840At2751 : Lite.pack q09.test 2751 18 = true := by decide +kernel
theorem q09Page840At2769 : Lite.pack q09.test 2769 18 = true := by decide +kernel
theorem q09Page840At2787 : Lite.pack q09.test 2787 18 = true := by decide +kernel
theorem q09Page840At2805 : Lite.pack q09.test 2805 18 = true := by decide +kernel
theorem q09Page840At2823 : Lite.pack q09.test 2823 18 = true := by decide +kernel
theorem q09Page840At2841 : Lite.pack q09.test 2841 18 = true := by decide +kernel
theorem q09Page840At2859 : Lite.pack q09.test 2859 18 = true := by decide +kernel
theorem q09Page840At2877 : Lite.pack q09.test 2877 18 = true := by decide +kernel
theorem q09Page840At2895 : Lite.pack q09.test 2895 18 = true := by decide +kernel
theorem q09Page840At2913 : Lite.pack q09.test 2913 18 = true := by decide +kernel
theorem q09Page840At2931 : Lite.pack q09.test 2931 18 = true := by decide +kernel
theorem q09Page840At2949 : Lite.pack q09.test 2949 18 = true := by decide +kernel
theorem q09Page840At2967 : Lite.pack q09.test 2967 18 = true := by decide +kernel
theorem q09Page840At2985 : Lite.pack q09.test 2985 18 = true := by decide +kernel
theorem q09Page840At3003 : Lite.pack q09.test 3003 18 = true := by decide +kernel
theorem q09Page840At3021 : Lite.pack q09.test 3021 18 = true := by decide +kernel
theorem q09Page840At3039 : Lite.pack q09.test 3039 18 = true := by decide +kernel
theorem q09Page840At3057 : Lite.pack q09.test 3057 18 = true := by decide +kernel
theorem q09Page840At3075 : Lite.pack q09.test 3075 18 = true := by decide +kernel
theorem q09Page840At3093 : Lite.pack q09.test 3093 18 = true := by decide +kernel
theorem q09Page840At3111 : Lite.pack q09.test 3111 18 = true := by decide +kernel
theorem q09Page840At3129 : Lite.pack q09.test 3129 18 = true := by decide +kernel
theorem q09Page840At3147 : Lite.pack q09.test 3147 18 = true := by decide +kernel
theorem q09Page840At3165 : Lite.pack q09.test 3165 18 = true := by decide +kernel
theorem q09Page840At3183 : Lite.pack q09.test 3183 18 = true := by decide +kernel
theorem q09Page840At3201 : Lite.pack q09.test 3201 18 = true := by decide +kernel
theorem q09Page840At3219 : Lite.pack q09.test 3219 18 = true := by decide +kernel
theorem q09Page840At3237 : Lite.pack q09.test 3237 12 = true := by decide +kernel

theorem q09Page840 : Lite.pack q09.test 2409 840 = true :=
  (Ladder.pair (f:=q09.test) (a:=2409) (b:=2985) (n:=576) (m:=264) rfl (Ladder.pair (f:=q09.test) (a:=2409) (b:=2697) (n:=288) (m:=288) rfl (Ladder.pair (f:=q09.test) (a:=2409) (b:=2553) (n:=144) (m:=144) rfl (Ladder.pair (f:=q09.test) (a:=2409) (b:=2481) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=2409) (b:=2445) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=2409) (b:=2427) (n:=18) (m:=18) rfl q09Page840At2409 q09Page840At2427) (Ladder.pair (f:=q09.test) (a:=2445) (b:=2463) (n:=18) (m:=18) rfl q09Page840At2445 q09Page840At2463)) (Ladder.pair (f:=q09.test) (a:=2481) (b:=2517) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=2481) (b:=2499) (n:=18) (m:=18) rfl q09Page840At2481 q09Page840At2499) (Ladder.pair (f:=q09.test) (a:=2517) (b:=2535) (n:=18) (m:=18) rfl q09Page840At2517 q09Page840At2535))) (Ladder.pair (f:=q09.test) (a:=2553) (b:=2625) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=2553) (b:=2589) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=2553) (b:=2571) (n:=18) (m:=18) rfl q09Page840At2553 q09Page840At2571) (Ladder.pair (f:=q09.test) (a:=2589) (b:=2607) (n:=18) (m:=18) rfl q09Page840At2589 q09Page840At2607)) (Ladder.pair (f:=q09.test) (a:=2625) (b:=2661) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=2625) (b:=2643) (n:=18) (m:=18) rfl q09Page840At2625 q09Page840At2643) (Ladder.pair (f:=q09.test) (a:=2661) (b:=2679) (n:=18) (m:=18) rfl q09Page840At2661 q09Page840At2679)))) (Ladder.pair (f:=q09.test) (a:=2697) (b:=2841) (n:=144) (m:=144) rfl (Ladder.pair (f:=q09.test) (a:=2697) (b:=2769) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=2697) (b:=2733) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=2697) (b:=2715) (n:=18) (m:=18) rfl q09Page840At2697 q09Page840At2715) (Ladder.pair (f:=q09.test) (a:=2733) (b:=2751) (n:=18) (m:=18) rfl q09Page840At2733 q09Page840At2751)) (Ladder.pair (f:=q09.test) (a:=2769) (b:=2805) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=2769) (b:=2787) (n:=18) (m:=18) rfl q09Page840At2769 q09Page840At2787) (Ladder.pair (f:=q09.test) (a:=2805) (b:=2823) (n:=18) (m:=18) rfl q09Page840At2805 q09Page840At2823))) (Ladder.pair (f:=q09.test) (a:=2841) (b:=2913) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=2841) (b:=2877) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=2841) (b:=2859) (n:=18) (m:=18) rfl q09Page840At2841 q09Page840At2859) (Ladder.pair (f:=q09.test) (a:=2877) (b:=2895) (n:=18) (m:=18) rfl q09Page840At2877 q09Page840At2895)) (Ladder.pair (f:=q09.test) (a:=2913) (b:=2949) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=2913) (b:=2931) (n:=18) (m:=18) rfl q09Page840At2913 q09Page840At2931) (Ladder.pair (f:=q09.test) (a:=2949) (b:=2967) (n:=18) (m:=18) rfl q09Page840At2949 q09Page840At2967))))) (Ladder.pair (f:=q09.test) (a:=2985) (b:=3129) (n:=144) (m:=120) rfl (Ladder.pair (f:=q09.test) (a:=2985) (b:=3057) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=2985) (b:=3021) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=2985) (b:=3003) (n:=18) (m:=18) rfl q09Page840At2985 q09Page840At3003) (Ladder.pair (f:=q09.test) (a:=3021) (b:=3039) (n:=18) (m:=18) rfl q09Page840At3021 q09Page840At3039)) (Ladder.pair (f:=q09.test) (a:=3057) (b:=3093) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3057) (b:=3075) (n:=18) (m:=18) rfl q09Page840At3057 q09Page840At3075) (Ladder.pair (f:=q09.test) (a:=3093) (b:=3111) (n:=18) (m:=18) rfl q09Page840At3093 q09Page840At3111))) (Ladder.pair (f:=q09.test) (a:=3129) (b:=3201) (n:=72) (m:=48) rfl (Ladder.pair (f:=q09.test) (a:=3129) (b:=3165) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3129) (b:=3147) (n:=18) (m:=18) rfl q09Page840At3129 q09Page840At3147) (Ladder.pair (f:=q09.test) (a:=3165) (b:=3183) (n:=18) (m:=18) rfl q09Page840At3165 q09Page840At3183)) (Ladder.pair (f:=q09.test) (a:=3201) (b:=3237) (n:=36) (m:=12) rfl (Ladder.pair (f:=q09.test) (a:=3201) (b:=3219) (n:=18) (m:=18) rfl q09Page840At3201 q09Page840At3219) q09Page840At3237))))

#print axioms q09Page840

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
