module
public import D37DeltaBloomSet08Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q08Page1680At3292 : Lite.pack q08.test 3292 18 = true := by decide +kernel
theorem q08Page1680At3310 : Lite.pack q08.test 3310 18 = true := by decide +kernel
theorem q08Page1680At3328 : Lite.pack q08.test 3328 18 = true := by decide +kernel
theorem q08Page1680At3346 : Lite.pack q08.test 3346 18 = true := by decide +kernel
theorem q08Page1680At3364 : Lite.pack q08.test 3364 18 = true := by decide +kernel
theorem q08Page1680At3382 : Lite.pack q08.test 3382 18 = true := by decide +kernel
theorem q08Page1680At3400 : Lite.pack q08.test 3400 18 = true := by decide +kernel
theorem q08Page1680At3418 : Lite.pack q08.test 3418 18 = true := by decide +kernel
theorem q08Page1680At3436 : Lite.pack q08.test 3436 18 = true := by decide +kernel
theorem q08Page1680At3454 : Lite.pack q08.test 3454 18 = true := by decide +kernel
theorem q08Page1680At3472 : Lite.pack q08.test 3472 18 = true := by decide +kernel
theorem q08Page1680At3490 : Lite.pack q08.test 3490 18 = true := by decide +kernel
theorem q08Page1680At3508 : Lite.pack q08.test 3508 18 = true := by decide +kernel
theorem q08Page1680At3526 : Lite.pack q08.test 3526 18 = true := by decide +kernel
theorem q08Page1680At3544 : Lite.pack q08.test 3544 18 = true := by decide +kernel
theorem q08Page1680At3562 : Lite.pack q08.test 3562 18 = true := by decide +kernel
theorem q08Page1680At3580 : Lite.pack q08.test 3580 18 = true := by decide +kernel
theorem q08Page1680At3598 : Lite.pack q08.test 3598 18 = true := by decide +kernel
theorem q08Page1680At3616 : Lite.pack q08.test 3616 18 = true := by decide +kernel
theorem q08Page1680At3634 : Lite.pack q08.test 3634 18 = true := by decide +kernel
theorem q08Page1680At3652 : Lite.pack q08.test 3652 18 = true := by decide +kernel
theorem q08Page1680At3670 : Lite.pack q08.test 3670 18 = true := by decide +kernel
theorem q08Page1680At3688 : Lite.pack q08.test 3688 18 = true := by decide +kernel
theorem q08Page1680At3706 : Lite.pack q08.test 3706 18 = true := by decide +kernel
theorem q08Page1680At3724 : Lite.pack q08.test 3724 18 = true := by decide +kernel
theorem q08Page1680At3742 : Lite.pack q08.test 3742 18 = true := by decide +kernel
theorem q08Page1680At3760 : Lite.pack q08.test 3760 18 = true := by decide +kernel
theorem q08Page1680At3778 : Lite.pack q08.test 3778 18 = true := by decide +kernel
theorem q08Page1680At3796 : Lite.pack q08.test 3796 18 = true := by decide +kernel
theorem q08Page1680At3814 : Lite.pack q08.test 3814 18 = true := by decide +kernel
theorem q08Page1680At3832 : Lite.pack q08.test 3832 18 = true := by decide +kernel
theorem q08Page1680At3850 : Lite.pack q08.test 3850 18 = true := by decide +kernel
theorem q08Page1680At3868 : Lite.pack q08.test 3868 18 = true := by decide +kernel
theorem q08Page1680At3886 : Lite.pack q08.test 3886 18 = true := by decide +kernel
theorem q08Page1680At3904 : Lite.pack q08.test 3904 18 = true := by decide +kernel
theorem q08Page1680At3922 : Lite.pack q08.test 3922 18 = true := by decide +kernel
theorem q08Page1680At3940 : Lite.pack q08.test 3940 18 = true := by decide +kernel
theorem q08Page1680At3958 : Lite.pack q08.test 3958 18 = true := by decide +kernel
theorem q08Page1680At3976 : Lite.pack q08.test 3976 18 = true := by decide +kernel
theorem q08Page1680At3994 : Lite.pack q08.test 3994 18 = true := by decide +kernel
theorem q08Page1680At4012 : Lite.pack q08.test 4012 18 = true := by decide +kernel
theorem q08Page1680At4030 : Lite.pack q08.test 4030 18 = true := by decide +kernel
theorem q08Page1680At4048 : Lite.pack q08.test 4048 18 = true := by decide +kernel
theorem q08Page1680At4066 : Lite.pack q08.test 4066 18 = true := by decide +kernel
theorem q08Page1680At4084 : Lite.pack q08.test 4084 18 = true := by decide +kernel
theorem q08Page1680At4102 : Lite.pack q08.test 4102 18 = true := by decide +kernel
theorem q08Page1680At4120 : Lite.pack q08.test 4120 12 = true := by decide +kernel

theorem q08Page1680 : Lite.pack q08.test 3292 840 = true :=
  (Ladder.pair (f:=q08.test) (a:=3292) (b:=3868) (n:=576) (m:=264) rfl (Ladder.pair (f:=q08.test) (a:=3292) (b:=3580) (n:=288) (m:=288) rfl (Ladder.pair (f:=q08.test) (a:=3292) (b:=3436) (n:=144) (m:=144) rfl (Ladder.pair (f:=q08.test) (a:=3292) (b:=3364) (n:=72) (m:=72) rfl (Ladder.pair (f:=q08.test) (a:=3292) (b:=3328) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=3292) (b:=3310) (n:=18) (m:=18) rfl q08Page1680At3292 q08Page1680At3310) (Ladder.pair (f:=q08.test) (a:=3328) (b:=3346) (n:=18) (m:=18) rfl q08Page1680At3328 q08Page1680At3346)) (Ladder.pair (f:=q08.test) (a:=3364) (b:=3400) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=3364) (b:=3382) (n:=18) (m:=18) rfl q08Page1680At3364 q08Page1680At3382) (Ladder.pair (f:=q08.test) (a:=3400) (b:=3418) (n:=18) (m:=18) rfl q08Page1680At3400 q08Page1680At3418))) (Ladder.pair (f:=q08.test) (a:=3436) (b:=3508) (n:=72) (m:=72) rfl (Ladder.pair (f:=q08.test) (a:=3436) (b:=3472) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=3436) (b:=3454) (n:=18) (m:=18) rfl q08Page1680At3436 q08Page1680At3454) (Ladder.pair (f:=q08.test) (a:=3472) (b:=3490) (n:=18) (m:=18) rfl q08Page1680At3472 q08Page1680At3490)) (Ladder.pair (f:=q08.test) (a:=3508) (b:=3544) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=3508) (b:=3526) (n:=18) (m:=18) rfl q08Page1680At3508 q08Page1680At3526) (Ladder.pair (f:=q08.test) (a:=3544) (b:=3562) (n:=18) (m:=18) rfl q08Page1680At3544 q08Page1680At3562)))) (Ladder.pair (f:=q08.test) (a:=3580) (b:=3724) (n:=144) (m:=144) rfl (Ladder.pair (f:=q08.test) (a:=3580) (b:=3652) (n:=72) (m:=72) rfl (Ladder.pair (f:=q08.test) (a:=3580) (b:=3616) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=3580) (b:=3598) (n:=18) (m:=18) rfl q08Page1680At3580 q08Page1680At3598) (Ladder.pair (f:=q08.test) (a:=3616) (b:=3634) (n:=18) (m:=18) rfl q08Page1680At3616 q08Page1680At3634)) (Ladder.pair (f:=q08.test) (a:=3652) (b:=3688) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=3652) (b:=3670) (n:=18) (m:=18) rfl q08Page1680At3652 q08Page1680At3670) (Ladder.pair (f:=q08.test) (a:=3688) (b:=3706) (n:=18) (m:=18) rfl q08Page1680At3688 q08Page1680At3706))) (Ladder.pair (f:=q08.test) (a:=3724) (b:=3796) (n:=72) (m:=72) rfl (Ladder.pair (f:=q08.test) (a:=3724) (b:=3760) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=3724) (b:=3742) (n:=18) (m:=18) rfl q08Page1680At3724 q08Page1680At3742) (Ladder.pair (f:=q08.test) (a:=3760) (b:=3778) (n:=18) (m:=18) rfl q08Page1680At3760 q08Page1680At3778)) (Ladder.pair (f:=q08.test) (a:=3796) (b:=3832) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=3796) (b:=3814) (n:=18) (m:=18) rfl q08Page1680At3796 q08Page1680At3814) (Ladder.pair (f:=q08.test) (a:=3832) (b:=3850) (n:=18) (m:=18) rfl q08Page1680At3832 q08Page1680At3850))))) (Ladder.pair (f:=q08.test) (a:=3868) (b:=4012) (n:=144) (m:=120) rfl (Ladder.pair (f:=q08.test) (a:=3868) (b:=3940) (n:=72) (m:=72) rfl (Ladder.pair (f:=q08.test) (a:=3868) (b:=3904) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=3868) (b:=3886) (n:=18) (m:=18) rfl q08Page1680At3868 q08Page1680At3886) (Ladder.pair (f:=q08.test) (a:=3904) (b:=3922) (n:=18) (m:=18) rfl q08Page1680At3904 q08Page1680At3922)) (Ladder.pair (f:=q08.test) (a:=3940) (b:=3976) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=3940) (b:=3958) (n:=18) (m:=18) rfl q08Page1680At3940 q08Page1680At3958) (Ladder.pair (f:=q08.test) (a:=3976) (b:=3994) (n:=18) (m:=18) rfl q08Page1680At3976 q08Page1680At3994))) (Ladder.pair (f:=q08.test) (a:=4012) (b:=4084) (n:=72) (m:=48) rfl (Ladder.pair (f:=q08.test) (a:=4012) (b:=4048) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=4012) (b:=4030) (n:=18) (m:=18) rfl q08Page1680At4012 q08Page1680At4030) (Ladder.pair (f:=q08.test) (a:=4048) (b:=4066) (n:=18) (m:=18) rfl q08Page1680At4048 q08Page1680At4066)) (Ladder.pair (f:=q08.test) (a:=4084) (b:=4120) (n:=36) (m:=12) rfl (Ladder.pair (f:=q08.test) (a:=4084) (b:=4102) (n:=18) (m:=18) rfl q08Page1680At4084 q08Page1680At4102) q08Page1680At4120))))

#print axioms q08Page1680

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
