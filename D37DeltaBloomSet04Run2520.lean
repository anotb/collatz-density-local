module
public import D37DeltaBloomSet04Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q04Page2520At4174 : Lite.pack q04.test 4174 18 = true := by decide +kernel
theorem q04Page2520At4192 : Lite.pack q04.test 4192 18 = true := by decide +kernel
theorem q04Page2520At4210 : Lite.pack q04.test 4210 18 = true := by decide +kernel
theorem q04Page2520At4228 : Lite.pack q04.test 4228 18 = true := by decide +kernel
theorem q04Page2520At4246 : Lite.pack q04.test 4246 18 = true := by decide +kernel
theorem q04Page2520At4264 : Lite.pack q04.test 4264 18 = true := by decide +kernel
theorem q04Page2520At4282 : Lite.pack q04.test 4282 18 = true := by decide +kernel
theorem q04Page2520At4300 : Lite.pack q04.test 4300 18 = true := by decide +kernel
theorem q04Page2520At4318 : Lite.pack q04.test 4318 18 = true := by decide +kernel
theorem q04Page2520At4336 : Lite.pack q04.test 4336 18 = true := by decide +kernel
theorem q04Page2520At4354 : Lite.pack q04.test 4354 18 = true := by decide +kernel
theorem q04Page2520At4372 : Lite.pack q04.test 4372 18 = true := by decide +kernel
theorem q04Page2520At4390 : Lite.pack q04.test 4390 18 = true := by decide +kernel
theorem q04Page2520At4408 : Lite.pack q04.test 4408 18 = true := by decide +kernel
theorem q04Page2520At4426 : Lite.pack q04.test 4426 18 = true := by decide +kernel
theorem q04Page2520At4444 : Lite.pack q04.test 4444 18 = true := by decide +kernel
theorem q04Page2520At4462 : Lite.pack q04.test 4462 18 = true := by decide +kernel
theorem q04Page2520At4480 : Lite.pack q04.test 4480 18 = true := by decide +kernel
theorem q04Page2520At4498 : Lite.pack q04.test 4498 18 = true := by decide +kernel
theorem q04Page2520At4516 : Lite.pack q04.test 4516 18 = true := by decide +kernel
theorem q04Page2520At4534 : Lite.pack q04.test 4534 18 = true := by decide +kernel
theorem q04Page2520At4552 : Lite.pack q04.test 4552 18 = true := by decide +kernel
theorem q04Page2520At4570 : Lite.pack q04.test 4570 18 = true := by decide +kernel
theorem q04Page2520At4588 : Lite.pack q04.test 4588 18 = true := by decide +kernel
theorem q04Page2520At4606 : Lite.pack q04.test 4606 18 = true := by decide +kernel
theorem q04Page2520At4624 : Lite.pack q04.test 4624 18 = true := by decide +kernel
theorem q04Page2520At4642 : Lite.pack q04.test 4642 18 = true := by decide +kernel
theorem q04Page2520At4660 : Lite.pack q04.test 4660 18 = true := by decide +kernel
theorem q04Page2520At4678 : Lite.pack q04.test 4678 18 = true := by decide +kernel
theorem q04Page2520At4696 : Lite.pack q04.test 4696 18 = true := by decide +kernel
theorem q04Page2520At4714 : Lite.pack q04.test 4714 18 = true := by decide +kernel
theorem q04Page2520At4732 : Lite.pack q04.test 4732 18 = true := by decide +kernel
theorem q04Page2520At4750 : Lite.pack q04.test 4750 18 = true := by decide +kernel
theorem q04Page2520At4768 : Lite.pack q04.test 4768 18 = true := by decide +kernel
theorem q04Page2520At4786 : Lite.pack q04.test 4786 18 = true := by decide +kernel
theorem q04Page2520At4804 : Lite.pack q04.test 4804 18 = true := by decide +kernel
theorem q04Page2520At4822 : Lite.pack q04.test 4822 18 = true := by decide +kernel
theorem q04Page2520At4840 : Lite.pack q04.test 4840 18 = true := by decide +kernel
theorem q04Page2520At4858 : Lite.pack q04.test 4858 18 = true := by decide +kernel
theorem q04Page2520At4876 : Lite.pack q04.test 4876 18 = true := by decide +kernel
theorem q04Page2520At4894 : Lite.pack q04.test 4894 18 = true := by decide +kernel
theorem q04Page2520At4912 : Lite.pack q04.test 4912 18 = true := by decide +kernel
theorem q04Page2520At4930 : Lite.pack q04.test 4930 18 = true := by decide +kernel
theorem q04Page2520At4948 : Lite.pack q04.test 4948 18 = true := by decide +kernel
theorem q04Page2520At4966 : Lite.pack q04.test 4966 18 = true := by decide +kernel
theorem q04Page2520At4984 : Lite.pack q04.test 4984 18 = true := by decide +kernel
theorem q04Page2520At5002 : Lite.pack q04.test 5002 12 = true := by decide +kernel

theorem q04Page2520 : Lite.pack q04.test 4174 840 = true :=
  (Ladder.pair (f:=q04.test) (a:=4174) (b:=4750) (n:=576) (m:=264) rfl (Ladder.pair (f:=q04.test) (a:=4174) (b:=4462) (n:=288) (m:=288) rfl (Ladder.pair (f:=q04.test) (a:=4174) (b:=4318) (n:=144) (m:=144) rfl (Ladder.pair (f:=q04.test) (a:=4174) (b:=4246) (n:=72) (m:=72) rfl (Ladder.pair (f:=q04.test) (a:=4174) (b:=4210) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4174) (b:=4192) (n:=18) (m:=18) rfl q04Page2520At4174 q04Page2520At4192) (Ladder.pair (f:=q04.test) (a:=4210) (b:=4228) (n:=18) (m:=18) rfl q04Page2520At4210 q04Page2520At4228)) (Ladder.pair (f:=q04.test) (a:=4246) (b:=4282) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4246) (b:=4264) (n:=18) (m:=18) rfl q04Page2520At4246 q04Page2520At4264) (Ladder.pair (f:=q04.test) (a:=4282) (b:=4300) (n:=18) (m:=18) rfl q04Page2520At4282 q04Page2520At4300))) (Ladder.pair (f:=q04.test) (a:=4318) (b:=4390) (n:=72) (m:=72) rfl (Ladder.pair (f:=q04.test) (a:=4318) (b:=4354) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4318) (b:=4336) (n:=18) (m:=18) rfl q04Page2520At4318 q04Page2520At4336) (Ladder.pair (f:=q04.test) (a:=4354) (b:=4372) (n:=18) (m:=18) rfl q04Page2520At4354 q04Page2520At4372)) (Ladder.pair (f:=q04.test) (a:=4390) (b:=4426) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4390) (b:=4408) (n:=18) (m:=18) rfl q04Page2520At4390 q04Page2520At4408) (Ladder.pair (f:=q04.test) (a:=4426) (b:=4444) (n:=18) (m:=18) rfl q04Page2520At4426 q04Page2520At4444)))) (Ladder.pair (f:=q04.test) (a:=4462) (b:=4606) (n:=144) (m:=144) rfl (Ladder.pair (f:=q04.test) (a:=4462) (b:=4534) (n:=72) (m:=72) rfl (Ladder.pair (f:=q04.test) (a:=4462) (b:=4498) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4462) (b:=4480) (n:=18) (m:=18) rfl q04Page2520At4462 q04Page2520At4480) (Ladder.pair (f:=q04.test) (a:=4498) (b:=4516) (n:=18) (m:=18) rfl q04Page2520At4498 q04Page2520At4516)) (Ladder.pair (f:=q04.test) (a:=4534) (b:=4570) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4534) (b:=4552) (n:=18) (m:=18) rfl q04Page2520At4534 q04Page2520At4552) (Ladder.pair (f:=q04.test) (a:=4570) (b:=4588) (n:=18) (m:=18) rfl q04Page2520At4570 q04Page2520At4588))) (Ladder.pair (f:=q04.test) (a:=4606) (b:=4678) (n:=72) (m:=72) rfl (Ladder.pair (f:=q04.test) (a:=4606) (b:=4642) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4606) (b:=4624) (n:=18) (m:=18) rfl q04Page2520At4606 q04Page2520At4624) (Ladder.pair (f:=q04.test) (a:=4642) (b:=4660) (n:=18) (m:=18) rfl q04Page2520At4642 q04Page2520At4660)) (Ladder.pair (f:=q04.test) (a:=4678) (b:=4714) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4678) (b:=4696) (n:=18) (m:=18) rfl q04Page2520At4678 q04Page2520At4696) (Ladder.pair (f:=q04.test) (a:=4714) (b:=4732) (n:=18) (m:=18) rfl q04Page2520At4714 q04Page2520At4732))))) (Ladder.pair (f:=q04.test) (a:=4750) (b:=4894) (n:=144) (m:=120) rfl (Ladder.pair (f:=q04.test) (a:=4750) (b:=4822) (n:=72) (m:=72) rfl (Ladder.pair (f:=q04.test) (a:=4750) (b:=4786) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4750) (b:=4768) (n:=18) (m:=18) rfl q04Page2520At4750 q04Page2520At4768) (Ladder.pair (f:=q04.test) (a:=4786) (b:=4804) (n:=18) (m:=18) rfl q04Page2520At4786 q04Page2520At4804)) (Ladder.pair (f:=q04.test) (a:=4822) (b:=4858) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4822) (b:=4840) (n:=18) (m:=18) rfl q04Page2520At4822 q04Page2520At4840) (Ladder.pair (f:=q04.test) (a:=4858) (b:=4876) (n:=18) (m:=18) rfl q04Page2520At4858 q04Page2520At4876))) (Ladder.pair (f:=q04.test) (a:=4894) (b:=4966) (n:=72) (m:=48) rfl (Ladder.pair (f:=q04.test) (a:=4894) (b:=4930) (n:=36) (m:=36) rfl (Ladder.pair (f:=q04.test) (a:=4894) (b:=4912) (n:=18) (m:=18) rfl q04Page2520At4894 q04Page2520At4912) (Ladder.pair (f:=q04.test) (a:=4930) (b:=4948) (n:=18) (m:=18) rfl q04Page2520At4930 q04Page2520At4948)) (Ladder.pair (f:=q04.test) (a:=4966) (b:=5002) (n:=36) (m:=12) rfl (Ladder.pair (f:=q04.test) (a:=4966) (b:=4984) (n:=18) (m:=18) rfl q04Page2520At4966 q04Page2520At4984) q04Page2520At5002))))

#print axioms q04Page2520

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
