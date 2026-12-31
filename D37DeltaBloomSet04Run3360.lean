module
public import D37DeltaBloomSet04Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q04Page3360At5014 : Lite.pack q04.test 5014 18 = true := by decide +kernel
theorem q04Page3360At5032 : Lite.pack q04.test 5032 18 = true := by decide +kernel
theorem q04Page3360At5050 : Lite.pack q04.test 5050 18 = true := by decide +kernel
theorem q04Page3360At5068 : Lite.pack q04.test 5068 18 = true := by decide +kernel
theorem q04Page3360At5086 : Lite.pack q04.test 5086 18 = true := by decide +kernel
theorem q04Page3360At5104 : Lite.pack q04.test 5104 18 = true := by decide +kernel
theorem q04Page3360At5122 : Lite.pack q04.test 5122 18 = true := by decide +kernel
theorem q04Page3360At5140 : Lite.pack q04.test 5140 18 = true := by decide +kernel
theorem q04Page3360At5158 : Lite.pack q04.test 5158 18 = true := by decide +kernel
theorem q04Page3360At5176 : Lite.pack q04.test 5176 18 = true := by decide +kernel
theorem q04Page3360At5194 : Lite.pack q04.test 5194 18 = true := by decide +kernel
theorem q04Page3360At5212 : Lite.pack q04.test 5212 18 = true := by decide +kernel
theorem q04Page3360At5230 : Lite.pack q04.test 5230 18 = true := by decide +kernel
theorem q04Page3360At5248 : Lite.pack q04.test 5248 18 = true := by decide +kernel
theorem q04Page3360At5266 : Lite.pack q04.test 5266 18 = true := by decide +kernel
theorem q04Page3360At5284 : Lite.pack q04.test 5284 18 = true := by decide +kernel
theorem q04Page3360At5302 : Lite.pack q04.test 5302 18 = true := by decide +kernel
theorem q04Page3360At5320 : Lite.pack q04.test 5320 18 = true := by decide +kernel
theorem q04Page3360At5338 : Lite.pack q04.test 5338 18 = true := by decide +kernel
theorem q04Page3360At5356 : Lite.pack q04.test 5356 18 = true := by decide +kernel
theorem q04Page3360At5374 : Lite.pack q04.test 5374 18 = true := by decide +kernel
theorem q04Page3360At5392 : Lite.pack q04.test 5392 18 = true := by decide +kernel
theorem q04Page3360At5410 : Lite.pack q04.test 5410 18 = true := by decide +kernel
theorem q04Page3360At5428 : Lite.pack q04.test 5428 18 = true := by decide +kernel
theorem q04Page3360At5446 : Lite.pack q04.test 5446 18 = true := by decide +kernel
theorem q04Page3360At5464 : Lite.pack q04.test 5464 18 = true := by decide +kernel
theorem q04Page3360At5482 : Lite.pack q04.test 5482 18 = true := by decide +kernel
theorem q04Page3360At5500 : Lite.pack q04.test 5500 18 = true := by decide +kernel
theorem q04Page3360At5518 : Lite.pack q04.test 5518 18 = true := by decide +kernel
theorem q04Page3360At5536 : Lite.pack q04.test 5536 18 = true := by decide +kernel
theorem q04Page3360At5554 : Lite.pack q04.test 5554 18 = true := by decide +kernel
theorem q04Page3360At5572 : Lite.pack q04.test 5572 18 = true := by decide +kernel
theorem q04Page3360At5590 : Lite.pack q04.test 5590 18 = true := by decide +kernel
theorem q04Page3360At5608 : Lite.pack q04.test 5608 18 = true := by decide +kernel
theorem q04Page3360At5626 : Lite.pack q04.test 5626 1 = true := by decide +kernel

theorem q04Page3360 : Lite.pack q04.test 5014 613 = true :=
  (Ladder.pair (f:=q04.test) (a:=5014) (b:=5590) (n:=576) (m:=37) rfl (Ladder.pair (f:=q04.test) (a:=5014) (b:=5302) (n:=288) (m:=288) rfl (Ladder.pair (f:=q04.test) (a:=5014) (b:=5158) (n:=144) (m:=144) rfl (Ladder.pair (f:=q04.test) (a:=5014) (b:=5086) (n:=72) (m:=72) rfl (Ladder.pair (f:=q04.test) (a:=5014) (b:=5050) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=5014) (b:=5032) (n:=18) (m:=18) rfl q04Page3360At5014 q04Page3360At5032) (Ladder.pair (f:=q04.test) (a:=5050) (b:=5068) (n:=18) (m:=18) rfl q04Page3360At5050 q04Page3360At5068)) (Ladder.pair (f:=q04.test) (a:=5086) (b:=5122) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=5086) (b:=5104) (n:=18) (m:=18) rfl q04Page3360At5086 q04Page3360At5104) (Ladder.pair (f:=q04.test) (a:=5122) (b:=5140) (n:=18) (m:=18) rfl q04Page3360At5122 q04Page3360At5140))) (Ladder.pair (f:=q04.test) (a:=5158) (b:=5230) (n:=72) (m:=72) rfl (Ladder.pair (f:=q04.test) (a:=5158) (b:=5194) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=5158) (b:=5176) (n:=18) (m:=18) rfl q04Page3360At5158 q04Page3360At5176) (Ladder.pair (f:=q04.test) (a:=5194) (b:=5212) (n:=18) (m:=18) rfl q04Page3360At5194 q04Page3360At5212)) (Ladder.pair (f:=q04.test) (a:=5230) (b:=5266) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=5230) (b:=5248) (n:=18) (m:=18) rfl q04Page3360At5230 q04Page3360At5248) (Ladder.pair (f:=q04.test) (a:=5266) (b:=5284) (n:=18) (m:=18) rfl q04Page3360At5266 q04Page3360At5284)))) (Ladder.pair (f:=q04.test) (a:=5302) (b:=5446) (n:=144) (m:=144) rfl (Ladder.pair (f:=q04.test) (a:=5302) (b:=5374) (n:=72) (m:=72) rfl (Ladder.pair (f:=q04.test) (a:=5302) (b:=5338) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=5302) (b:=5320) (n:=18) (m:=18) rfl q04Page3360At5302 q04Page3360At5320) (Ladder.pair (f:=q04.test) (a:=5338) (b:=5356) (n:=18) (m:=18) rfl q04Page3360At5338 q04Page3360At5356)) (Ladder.pair (f:=q04.test) (a:=5374) (b:=5410) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=5374) (b:=5392) (n:=18) (m:=18) rfl q04Page3360At5374 q04Page3360At5392) (Ladder.pair (f:=q04.test) (a:=5410) (b:=5428) (n:=18) (m:=18) rfl q04Page3360At5410 q04Page3360At5428))) (Ladder.pair (f:=q04.test) (a:=5446) (b:=5518) (n:=72) (m:=72) rfl (Ladder.pair (f:=q04.test) (a:=5446) (b:=5482) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=5446) (b:=5464) (n:=18) (m:=18) rfl q04Page3360At5446 q04Page3360At5464) (Ladder.pair (f:=q04.test) (a:=5482) (b:=5500) (n:=18) (m:=18) rfl q04Page3360At5482 q04Page3360At5500)) (Ladder.pair (f:=q04.test) (a:=5518) (b:=5554) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=5518) (b:=5536) (n:=18) (m:=18) rfl q04Page3360At5518 q04Page3360At5536) (Ladder.pair (f:=q04.test) (a:=5554) (b:=5572) (n:=18) (m:=18) rfl q04Page3360At5554 q04Page3360At5572))))) (Ladder.pair (f:=q04.test) (a:=5590) (b:=5626) (n:=36) (m:=1) rfl (Ladder.pair (f:=q04.test) (a:=5590) (b:=5608) (n:=18) (m:=18) rfl q04Page3360At5590 q04Page3360At5608) q04Page3360At5626))

#print axioms q04Page3360

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
