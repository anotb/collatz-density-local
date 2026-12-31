module
public import D37DeltaQuadTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem line24576At24576 : Lite.pack (test table) 24576 96 = true := by decide +kernel
theorem line24576At24672 : Lite.pack (test table) 24672 96 = true := by decide +kernel
theorem line24576At24768 : Lite.pack (test table) 24768 96 = true := by decide +kernel
theorem line24576At24864 : Lite.pack (test table) 24864 96 = true := by decide +kernel
theorem line24576At24960 : Lite.pack (test table) 24960 96 = true := by decide +kernel
theorem line24576At25056 : Lite.pack (test table) 25056 96 = true := by decide +kernel
theorem line24576At25152 : Lite.pack (test table) 25152 96 = true := by decide +kernel
theorem line24576At25248 : Lite.pack (test table) 25248 96 = true := by decide +kernel
theorem line24576At25344 : Lite.pack (test table) 25344 96 = true := by decide +kernel
theorem line24576At25440 : Lite.pack (test table) 25440 96 = true := by decide +kernel
theorem line24576At25536 : Lite.pack (test table) 25536 96 = true := by decide +kernel
theorem line24576At25632 : Lite.pack (test table) 25632 96 = true := by decide +kernel
theorem line24576At25728 : Lite.pack (test table) 25728 96 = true := by decide +kernel
theorem line24576At25824 : Lite.pack (test table) 25824 96 = true := by decide +kernel
theorem line24576At25920 : Lite.pack (test table) 25920 96 = true := by decide +kernel
theorem line24576At26016 : Lite.pack (test table) 26016 96 = true := by decide +kernel
theorem line24576At26112 : Lite.pack (test table) 26112 96 = true := by decide +kernel
theorem line24576At26208 : Lite.pack (test table) 26208 96 = true := by decide +kernel
theorem line24576At26304 : Lite.pack (test table) 26304 96 = true := by decide +kernel
theorem line24576At26400 : Lite.pack (test table) 26400 96 = true := by decide +kernel
theorem line24576At26496 : Lite.pack (test table) 26496 96 = true := by decide +kernel
theorem line24576At26592 : Lite.pack (test table) 26592 96 = true := by decide +kernel
theorem line24576At26688 : Lite.pack (test table) 26688 96 = true := by decide +kernel
theorem line24576At26784 : Lite.pack (test table) 26784 96 = true := by decide +kernel
theorem line24576At26880 : Lite.pack (test table) 26880 28 = true := by decide +kernel

theorem line24576 : Lite.pack (test table) 24576 2332 = true :=
  (Ladder.pair (f:=(test table)) (a:=24576) (b:=26112) (n:=1536) (m:=796) rfl (Ladder.pair (f:=(test table)) (a:=24576) (b:=25344) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=24576) (b:=24960) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=24576) (b:=24768) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=24576) (b:=24672) (n:=96) (m:=96) rfl line24576At24576 line24576At24672) (Ladder.pair (f:=(test table)) (a:=24768) (b:=24864) (n:=96) (m:=96) rfl line24576At24768 line24576At24864)) (Ladder.pair (f:=(test table)) (a:=24960) (b:=25152) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=24960) (b:=25056) (n:=96) (m:=96) rfl line24576At24960 line24576At25056) (Ladder.pair (f:=(test table)) (a:=25152) (b:=25248) (n:=96) (m:=96) rfl line24576At25152 line24576At25248))) (Ladder.pair (f:=(test table)) (a:=25344) (b:=25728) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=25344) (b:=25536) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=25344) (b:=25440) (n:=96) (m:=96) rfl line24576At25344 line24576At25440) (Ladder.pair (f:=(test table)) (a:=25536) (b:=25632) (n:=96) (m:=96) rfl line24576At25536 line24576At25632)) (Ladder.pair (f:=(test table)) (a:=25728) (b:=25920) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=25728) (b:=25824) (n:=96) (m:=96) rfl line24576At25728 line24576At25824) (Ladder.pair (f:=(test table)) (a:=25920) (b:=26016) (n:=96) (m:=96) rfl line24576At25920 line24576At26016)))) (Ladder.pair (f:=(test table)) (a:=26112) (b:=26880) (n:=768) (m:=28) rfl (Ladder.pair (f:=(test table)) (a:=26112) (b:=26496) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=26112) (b:=26304) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=26112) (b:=26208) (n:=96) (m:=96) rfl line24576At26112 line24576At26208) (Ladder.pair (f:=(test table)) (a:=26304) (b:=26400) (n:=96) (m:=96) rfl line24576At26304 line24576At26400)) (Ladder.pair (f:=(test table)) (a:=26496) (b:=26688) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=26496) (b:=26592) (n:=96) (m:=96) rfl line24576At26496 line24576At26592) (Ladder.pair (f:=(test table)) (a:=26688) (b:=26784) (n:=96) (m:=96) rfl line24576At26688 line24576At26784))) line24576At26880))

#print axioms line24576

end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
