module
public import D37SlimBlock2

/-! Generated from the additional schedules by Lite/Pilot. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman.SlimSet
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

theorem step24704 : Tape.Verified B L 24704 :=
  Tape.Verified.more (a:=24576) (n:=128) step24576 (by decide +kernel)
theorem step24832 : Tape.Verified B L 24832 :=
  Tape.Verified.more (a:=24704) (n:=128) step24704 (by decide +kernel)
theorem step24960 : Tape.Verified B L 24960 :=
  Tape.Verified.more (a:=24832) (n:=128) step24832 (by decide +kernel)
theorem step25088 : Tape.Verified B L 25088 :=
  Tape.Verified.more (a:=24960) (n:=128) step24960 (by decide +kernel)
theorem step25216 : Tape.Verified B L 25216 :=
  Tape.Verified.more (a:=25088) (n:=128) step25088 (by decide +kernel)
theorem step25344 : Tape.Verified B L 25344 :=
  Tape.Verified.more (a:=25216) (n:=128) step25216 (by decide +kernel)
theorem step25472 : Tape.Verified B L 25472 :=
  Tape.Verified.more (a:=25344) (n:=128) step25344 (by decide +kernel)
theorem step25600 : Tape.Verified B L 25600 :=
  Tape.Verified.more (a:=25472) (n:=128) step25472 (by decide +kernel)
theorem step25728 : Tape.Verified B L 25728 :=
  Tape.Verified.more (a:=25600) (n:=128) step25600 (by decide +kernel)
theorem step25856 : Tape.Verified B L 25856 :=
  Tape.Verified.more (a:=25728) (n:=128) step25728 (by decide +kernel)
theorem step25984 : Tape.Verified B L 25984 :=
  Tape.Verified.more (a:=25856) (n:=128) step25856 (by decide +kernel)
theorem step26083 : Tape.Verified B L 26083 :=
  Tape.Verified.more (a:=25984) (n:=99) step25984 (by decide +kernel)

#print axioms step26083
end CollatzLocal.Narrow.DensityRoute.Port.Bellman.SlimSet
end
