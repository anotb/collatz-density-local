module
public import SpanHarvestBatch0
public import SpanHarvestBatch6
public import SpanHarvestBatch9
public import SpanHarvestBatch11
public import SpanHarvestBatch15
public import SpanHarvestBatch17
public import SpanHarvestBatch18
public import SpanHarvestBatch19
public import SpanHarvestBatch22
public import SpanHarvestBatch23
public import SpanHarvestBatch24
public import SpanHarvestBatch26
public import SpanHarvestBatch29
public import SpanHarvestBatch30
public import SpanHarvestBatch31
public import SpanHarvestBatch32
public import SpanHarvestBatch33
public import SpanHarvestBatch34
public import SpanHarvestBatch35
public import SpanHarvestBatch36
public import SpanHarvestBatch37
public import SpanHarvestBatch38
public import SpanHarvestBatch40
public import SpanHarvestBatch43
public import SpanHarvestBatch44
public import SpanHarvestBatch45
public import SpanHarvestBatch46
public import SpanHarvestBatch47
public import SpanHarvestBatch48
public import SpanHarvestBatch49
public import SpanHarvestBatch50
public import SpanHarvestBatch51
public import SpanHarvestBatch52
public import SpanHarvestBatch53
public import SpanHarvestBatch54
public import SpanHarvestBatch57
public import SpanHarvestBatch58
public import SpanHarvestBatch59
public import SpanHarvestBatch60
public import SpanHarvestBatch61
public import SpanHarvestBatch62
public import SpanHarvestBatch63
public import SpanHarvestBatch64
public import SpanHarvestBatch65
public import SpanHarvestBatch66
public import SpanHarvestBatch67
public import SpanHarvestBatch68
public import SpanHarvestBatch69
public import SpanHarvestBatch70
public import SpanHarvestBatch71

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem complete : Lite.pack wires 0 72 = true :=
  (Ladder.pair (f:=wires) (a:=0) (b:=45) (n:=45) (m:=27) rfl (Ladder.pair (f:=wires) (a:=0) (b:=29) (n:=29) (m:=16) rfl (Ladder.pair (f:=wires) (a:=0) (b:=18) (n:=18) (m:=11) rfl (Ladder.pair (f:=wires) (a:=0) (b:=11) (n:=11) (m:=7) rfl (Ladder.pair (f:=wires) (a:=0) (b:=6) (n:=6) (m:=5) rfl pack0 (Ladder.pair (f:=wires) (a:=6) (b:=9) (n:=3) (m:=2) rfl pack6 pack9)) (Ladder.pair (f:=wires) (a:=11) (b:=15) (n:=4) (m:=3) rfl pack11 (Ladder.pair (f:=wires) (a:=15) (b:=17) (n:=2) (m:=1) rfl pack15 pack17))) (Ladder.pair (f:=wires) (a:=18) (b:=23) (n:=5) (m:=6) rfl (Ladder.pair (f:=wires) (a:=18) (b:=19) (n:=1) (m:=4) rfl pack18 (Ladder.pair (f:=wires) (a:=19) (b:=22) (n:=3) (m:=1) rfl pack19 pack22)) (Ladder.pair (f:=wires) (a:=23) (b:=24) (n:=1) (m:=5) rfl pack23 (Ladder.pair (f:=wires) (a:=24) (b:=26) (n:=2) (m:=3) rfl pack24 pack26)))) (Ladder.pair (f:=wires) (a:=29) (b:=35) (n:=6) (m:=10) rfl (Ladder.pair (f:=wires) (a:=29) (b:=32) (n:=3) (m:=3) rfl (Ladder.pair (f:=wires) (a:=29) (b:=30) (n:=1) (m:=2) rfl pack29 (Ladder.pair (f:=wires) (a:=30) (b:=31) (n:=1) (m:=1) rfl pack30 pack31)) (Ladder.pair (f:=wires) (a:=32) (b:=33) (n:=1) (m:=2) rfl pack32 (Ladder.pair (f:=wires) (a:=33) (b:=34) (n:=1) (m:=1) rfl pack33 pack34))) (Ladder.pair (f:=wires) (a:=35) (b:=38) (n:=3) (m:=7) rfl (Ladder.pair (f:=wires) (a:=35) (b:=36) (n:=1) (m:=2) rfl pack35 (Ladder.pair (f:=wires) (a:=36) (b:=37) (n:=1) (m:=1) rfl pack36 pack37)) (Ladder.pair (f:=wires) (a:=38) (b:=43) (n:=5) (m:=2) rfl (Ladder.pair (f:=wires) (a:=38) (b:=40) (n:=2) (m:=3) rfl pack38 pack40) (Ladder.pair (f:=wires) (a:=43) (b:=44) (n:=1) (m:=1) rfl pack43 pack44))))) (Ladder.pair (f:=wires) (a:=45) (b:=59) (n:=14) (m:=13) rfl (Ladder.pair (f:=wires) (a:=45) (b:=51) (n:=6) (m:=8) rfl (Ladder.pair (f:=wires) (a:=45) (b:=48) (n:=3) (m:=3) rfl (Ladder.pair (f:=wires) (a:=45) (b:=46) (n:=1) (m:=2) rfl pack45 (Ladder.pair (f:=wires) (a:=46) (b:=47) (n:=1) (m:=1) rfl pack46 pack47)) (Ladder.pair (f:=wires) (a:=48) (b:=49) (n:=1) (m:=2) rfl pack48 (Ladder.pair (f:=wires) (a:=49) (b:=50) (n:=1) (m:=1) rfl pack49 pack50))) (Ladder.pair (f:=wires) (a:=51) (b:=54) (n:=3) (m:=5) rfl (Ladder.pair (f:=wires) (a:=51) (b:=52) (n:=1) (m:=2) rfl pack51 (Ladder.pair (f:=wires) (a:=52) (b:=53) (n:=1) (m:=1) rfl pack52 pack53)) (Ladder.pair (f:=wires) (a:=54) (b:=57) (n:=3) (m:=2) rfl pack54 (Ladder.pair (f:=wires) (a:=57) (b:=58) (n:=1) (m:=1) rfl pack57 pack58)))) (Ladder.pair (f:=wires) (a:=59) (b:=65) (n:=6) (m:=7) rfl (Ladder.pair (f:=wires) (a:=59) (b:=62) (n:=3) (m:=3) rfl (Ladder.pair (f:=wires) (a:=59) (b:=60) (n:=1) (m:=2) rfl pack59 (Ladder.pair (f:=wires) (a:=60) (b:=61) (n:=1) (m:=1) rfl pack60 pack61)) (Ladder.pair (f:=wires) (a:=62) (b:=63) (n:=1) (m:=2) rfl pack62 (Ladder.pair (f:=wires) (a:=63) (b:=64) (n:=1) (m:=1) rfl pack63 pack64))) (Ladder.pair (f:=wires) (a:=65) (b:=68) (n:=3) (m:=4) rfl (Ladder.pair (f:=wires) (a:=65) (b:=66) (n:=1) (m:=2) rfl pack65 (Ladder.pair (f:=wires) (a:=66) (b:=67) (n:=1) (m:=1) rfl pack66 pack67)) (Ladder.pair (f:=wires) (a:=68) (b:=70) (n:=2) (m:=2) rfl (Ladder.pair (f:=wires) (a:=68) (b:=69) (n:=1) (m:=1) rfl pack68 pack69) (Ladder.pair (f:=wires) (a:=70) (b:=71) (n:=1) (m:=1) rfl pack70 pack71))))))

#print axioms complete
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
