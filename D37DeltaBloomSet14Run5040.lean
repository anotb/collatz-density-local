module
public import D37DeltaBloomSet14Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q14Page5040At6436 : Lite.pack q14.test 6436 18 = true := by decide +kernel
theorem q14Page5040At6454 : Lite.pack q14.test 6454 18 = true := by decide +kernel
theorem q14Page5040At6472 : Lite.pack q14.test 6472 18 = true := by decide +kernel
theorem q14Page5040At6490 : Lite.pack q14.test 6490 18 = true := by decide +kernel
theorem q14Page5040At6508 : Lite.pack q14.test 6508 18 = true := by decide +kernel
theorem q14Page5040At6526 : Lite.pack q14.test 6526 18 = true := by decide +kernel
theorem q14Page5040At6544 : Lite.pack q14.test 6544 18 = true := by decide +kernel
theorem q14Page5040At6562 : Lite.pack q14.test 6562 18 = true := by decide +kernel
theorem q14Page5040At6580 : Lite.pack q14.test 6580 18 = true := by decide +kernel
theorem q14Page5040At6598 : Lite.pack q14.test 6598 18 = true := by decide +kernel
theorem q14Page5040At6616 : Lite.pack q14.test 6616 18 = true := by decide +kernel
theorem q14Page5040At6634 : Lite.pack q14.test 6634 18 = true := by decide +kernel
theorem q14Page5040At6652 : Lite.pack q14.test 6652 18 = true := by decide +kernel
theorem q14Page5040At6670 : Lite.pack q14.test 6670 18 = true := by decide +kernel
theorem q14Page5040At6688 : Lite.pack q14.test 6688 18 = true := by decide +kernel
theorem q14Page5040At6706 : Lite.pack q14.test 6706 18 = true := by decide +kernel
theorem q14Page5040At6724 : Lite.pack q14.test 6724 18 = true := by decide +kernel
theorem q14Page5040At6742 : Lite.pack q14.test 6742 18 = true := by decide +kernel
theorem q14Page5040At6760 : Lite.pack q14.test 6760 18 = true := by decide +kernel
theorem q14Page5040At6778 : Lite.pack q14.test 6778 18 = true := by decide +kernel
theorem q14Page5040At6796 : Lite.pack q14.test 6796 18 = true := by decide +kernel
theorem q14Page5040At6814 : Lite.pack q14.test 6814 18 = true := by decide +kernel
theorem q14Page5040At6832 : Lite.pack q14.test 6832 18 = true := by decide +kernel
theorem q14Page5040At6850 : Lite.pack q14.test 6850 18 = true := by decide +kernel
theorem q14Page5040At6868 : Lite.pack q14.test 6868 18 = true := by decide +kernel
theorem q14Page5040At6886 : Lite.pack q14.test 6886 18 = true := by decide +kernel
theorem q14Page5040At6904 : Lite.pack q14.test 6904 18 = true := by decide +kernel
theorem q14Page5040At6922 : Lite.pack q14.test 6922 18 = true := by decide +kernel
theorem q14Page5040At6940 : Lite.pack q14.test 6940 18 = true := by decide +kernel
theorem q14Page5040At6958 : Lite.pack q14.test 6958 18 = true := by decide +kernel
theorem q14Page5040At6976 : Lite.pack q14.test 6976 18 = true := by decide +kernel
theorem q14Page5040At6994 : Lite.pack q14.test 6994 18 = true := by decide +kernel
theorem q14Page5040At7012 : Lite.pack q14.test 7012 4 = true := by decide +kernel

theorem q14Page5040 : Lite.pack q14.test 6436 580 = true :=
  (Ladder.pair (f:=q14.test) (a:=6436) (b:=7012) (n:=576) (m:=4) rfl (Ladder.pair (f:=q14.test) (a:=6436) (b:=6724) (n:=288) (m:=288) rfl (Ladder.pair (f:=q14.test) (a:=6436) (b:=6580) (n:=144) (m:=144) rfl (Ladder.pair (f:=q14.test) (a:=6436) (b:=6508) (n:=72) (m:=72) rfl (Ladder.pair (f:=q14.test) (a:=6436) (b:=6472) (n:=36) (m:=36) rfl (Ladder.pair (f:=q14.test) (a:=6436) (b:=6454) (n:=18) (m:=18) rfl q14Page5040At6436 q14Page5040At6454) (Ladder.pair (f:=q14.test) (a:=6472) (b:=6490) (n:=18) (m:=18) rfl q14Page5040At6472 q14Page5040At6490)) (Ladder.pair (f:=q14.test) (a:=6508) (b:=6544) (n:=36) (m:=36) rfl (Ladder.pair (f:=q14.test) (a:=6508) (b:=6526) (n:=18) (m:=18) rfl q14Page5040At6508 q14Page5040At6526) (Ladder.pair (f:=q14.test) (a:=6544) (b:=6562) (n:=18) (m:=18) rfl q14Page5040At6544 q14Page5040At6562))) (Ladder.pair (f:=q14.test) (a:=6580) (b:=6652) (n:=72) (m:=72) rfl (Ladder.pair (f:=q14.test) (a:=6580) (b:=6616) (n:=36) (m:=36) rfl (Ladder.pair (f:=q14.test) (a:=6580) (b:=6598) (n:=18) (m:=18) rfl q14Page5040At6580 q14Page5040At6598) (Ladder.pair (f:=q14.test) (a:=6616) (b:=6634) (n:=18) (m:=18) rfl q14Page5040At6616 q14Page5040At6634)) (Ladder.pair (f:=q14.test) (a:=6652) (b:=6688) (n:=36) (m:=36) rfl (Ladder.pair (f:=q14.test) (a:=6652) (b:=6670) (n:=18) (m:=18) rfl q14Page5040At6652 q14Page5040At6670) (Ladder.pair (f:=q14.test) (a:=6688) (b:=6706) (n:=18) (m:=18) rfl q14Page5040At6688 q14Page5040At6706)))) (Ladder.pair (f:=q14.test) (a:=6724) (b:=6868) (n:=144) (m:=144) rfl (Ladder.pair (f:=q14.test) (a:=6724) (b:=6796) (n:=72) (m:=72) rfl (Ladder.pair (f:=q14.test) (a:=6724) (b:=6760) (n:=36) (m:=36) rfl (Ladder.pair (f:=q14.test) (a:=6724) (b:=6742) (n:=18) (m:=18) rfl q14Page5040At6724 q14Page5040At6742) (Ladder.pair (f:=q14.test) (a:=6760) (b:=6778) (n:=18) (m:=18) rfl q14Page5040At6760 q14Page5040At6778)) (Ladder.pair (f:=q14.test) (a:=6796) (b:=6832) (n:=36) (m:=36) rfl (Ladder.pair (f:=q14.test) (a:=6796) (b:=6814) (n:=18) (m:=18) rfl q14Page5040At6796 q14Page5040At6814) (Ladder.pair (f:=q14.test) (a:=6832) (b:=6850) (n:=18) (m:=18) rfl q14Page5040At6832 q14Page5040At6850))) (Ladder.pair (f:=q14.test) (a:=6868) (b:=6940) (n:=72) (m:=72) rfl (Ladder.pair (f:=q14.test) (a:=6868) (b:=6904) (n:=36) (m:=36) rfl (Ladder.pair (f:=q14.test) (a:=6868) (b:=6886) (n:=18) (m:=18) rfl q14Page5040At6868 q14Page5040At6886) (Ladder.pair (f:=q14.test) (a:=6904) (b:=6922) (n:=18) (m:=18) rfl q14Page5040At6904 q14Page5040At6922)) (Ladder.pair (f:=q14.test) (a:=6940) (b:=6976) (n:=36) (m:=36) rfl (Ladder.pair (f:=q14.test) (a:=6940) (b:=6958) (n:=18) (m:=18) rfl q14Page5040At6940 q14Page5040At6958) (Ladder.pair (f:=q14.test) (a:=6976) (b:=6994) (n:=18) (m:=18) rfl q14Page5040At6976 q14Page5040At6994))))) q14Page5040At7012)

#print axioms q14Page5040

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
