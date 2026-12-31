module
public import D37DeltaIceHarvestBatch0
public import D37DeltaIceHarvestBatch7
public import D37DeltaIceHarvestBatch11
public import D37DeltaIceHarvestBatch14
public import D37DeltaIceHarvestBatch17
public import D37DeltaIceHarvestBatch19
public import D37DeltaIceHarvestBatch21
public import D37DeltaIceHarvestBatch23
public import D37DeltaIceHarvestBatch24
public import D37DeltaIceHarvestBatch26
public import D37DeltaIceHarvestBatch27
public import D37DeltaIceHarvestBatch28
public import D37DeltaIceHarvestBatch29
public import D37DeltaIceHarvestBatch30
public import D37DeltaIceHarvestBatch33
public import D37DeltaIceHarvestBatch36
public import D37DeltaIceHarvestBatch37
public import D37DeltaIceHarvestBatch38
public import D37DeltaIceHarvestBatch39
public import D37DeltaIceHarvestBatch40
public import D37DeltaIceHarvestBatch41
public import D37DeltaIceHarvestBatch42
public import D37DeltaIceHarvestBatch43
public import D37DeltaIceHarvestBatch44
public import D37DeltaIceHarvestBatch45
public import D37DeltaIceHarvestBatch48
public import D37DeltaIceHarvestBatch52
public import D37DeltaIceHarvestBatch53
public import D37DeltaIceHarvestBatch54
public import D37DeltaIceHarvestBatch55
public import D37DeltaIceHarvestBatch56
public import D37DeltaIceHarvestBatch57
public import D37DeltaIceHarvestBatch58
public import D37DeltaIceHarvestBatch59
public import D37DeltaIceHarvestBatch60
public import D37DeltaIceHarvestBatch61
public import D37DeltaIceHarvestBatch62
public import D37DeltaIceHarvestBatch63
public import D37DeltaIceHarvestBatch64
public import D37DeltaIceHarvestBatch67
public import D37DeltaIceHarvestBatch68
public import D37DeltaIceHarvestBatch69
public import D37DeltaIceHarvestBatch70
public import D37DeltaIceHarvestBatch71
public import D37DeltaIceHarvestBatch72
public import D37DeltaIceHarvestBatch73
public import D37DeltaIceHarvestBatch74
public import D37DeltaIceHarvestBatch75
public import D37DeltaIceHarvestBatch76
public import D37DeltaIceHarvestBatch77
public import D37DeltaIceHarvestBatch78
public import D37DeltaIceHarvestBatch79

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem complete : Lite.pack wires 0 80 = true :=
  (Ladder.pair (f:=wires) (a:=0) (b:=52) (n:=52) (m:=28) rfl (Ladder.pair (f:=wires) (a:=0) (b:=30) (n:=30) (m:=22) rfl (Ladder.pair (f:=wires) (a:=0) (b:=21) (n:=21) (m:=9) rfl (Ladder.pair (f:=wires) (a:=0) (b:=14) (n:=14) (m:=7) rfl (Ladder.pair (f:=wires) (a:=0) (b:=7) (n:=7) (m:=7) rfl pack0 (Ladder.pair (f:=wires) (a:=7) (b:=11) (n:=4) (m:=3) rfl pack7 pack11)) (Ladder.pair (f:=wires) (a:=14) (b:=17) (n:=3) (m:=4) rfl pack14 (Ladder.pair (f:=wires) (a:=17) (b:=19) (n:=2) (m:=2) rfl pack17 pack19))) (Ladder.pair (f:=wires) (a:=21) (b:=26) (n:=5) (m:=4) rfl (Ladder.pair (f:=wires) (a:=21) (b:=23) (n:=2) (m:=3) rfl pack21 (Ladder.pair (f:=wires) (a:=23) (b:=24) (n:=1) (m:=2) rfl pack23 pack24)) (Ladder.pair (f:=wires) (a:=26) (b:=28) (n:=2) (m:=2) rfl (Ladder.pair (f:=wires) (a:=26) (b:=27) (n:=1) (m:=1) rfl pack26 pack27) (Ladder.pair (f:=wires) (a:=28) (b:=29) (n:=1) (m:=1) rfl pack28 pack29)))) (Ladder.pair (f:=wires) (a:=30) (b:=40) (n:=10) (m:=12) rfl (Ladder.pair (f:=wires) (a:=30) (b:=37) (n:=7) (m:=3) rfl (Ladder.pair (f:=wires) (a:=30) (b:=33) (n:=3) (m:=4) rfl pack30 (Ladder.pair (f:=wires) (a:=33) (b:=36) (n:=3) (m:=1) rfl pack33 pack36)) (Ladder.pair (f:=wires) (a:=37) (b:=38) (n:=1) (m:=2) rfl pack37 (Ladder.pair (f:=wires) (a:=38) (b:=39) (n:=1) (m:=1) rfl pack38 pack39))) (Ladder.pair (f:=wires) (a:=40) (b:=43) (n:=3) (m:=9) rfl (Ladder.pair (f:=wires) (a:=40) (b:=41) (n:=1) (m:=2) rfl pack40 (Ladder.pair (f:=wires) (a:=41) (b:=42) (n:=1) (m:=1) rfl pack41 pack42)) (Ladder.pair (f:=wires) (a:=43) (b:=45) (n:=2) (m:=7) rfl (Ladder.pair (f:=wires) (a:=43) (b:=44) (n:=1) (m:=1) rfl pack43 pack44) (Ladder.pair (f:=wires) (a:=45) (b:=48) (n:=3) (m:=4) rfl pack45 pack48))))) (Ladder.pair (f:=wires) (a:=52) (b:=67) (n:=15) (m:=13) rfl (Ladder.pair (f:=wires) (a:=52) (b:=58) (n:=6) (m:=9) rfl (Ladder.pair (f:=wires) (a:=52) (b:=55) (n:=3) (m:=3) rfl (Ladder.pair (f:=wires) (a:=52) (b:=53) (n:=1) (m:=2) rfl pack52 (Ladder.pair (f:=wires) (a:=53) (b:=54) (n:=1) (m:=1) rfl pack53 pack54)) (Ladder.pair (f:=wires) (a:=55) (b:=56) (n:=1) (m:=2) rfl pack55 (Ladder.pair (f:=wires) (a:=56) (b:=57) (n:=1) (m:=1) rfl pack56 pack57))) (Ladder.pair (f:=wires) (a:=58) (b:=61) (n:=3) (m:=6) rfl (Ladder.pair (f:=wires) (a:=58) (b:=59) (n:=1) (m:=2) rfl pack58 (Ladder.pair (f:=wires) (a:=59) (b:=60) (n:=1) (m:=1) rfl pack59 pack60)) (Ladder.pair (f:=wires) (a:=61) (b:=63) (n:=2) (m:=4) rfl (Ladder.pair (f:=wires) (a:=61) (b:=62) (n:=1) (m:=1) rfl pack61 pack62) (Ladder.pair (f:=wires) (a:=63) (b:=64) (n:=1) (m:=3) rfl pack63 pack64)))) (Ladder.pair (f:=wires) (a:=67) (b:=73) (n:=6) (m:=7) rfl (Ladder.pair (f:=wires) (a:=67) (b:=70) (n:=3) (m:=3) rfl (Ladder.pair (f:=wires) (a:=67) (b:=68) (n:=1) (m:=2) rfl pack67 (Ladder.pair (f:=wires) (a:=68) (b:=69) (n:=1) (m:=1) rfl pack68 pack69)) (Ladder.pair (f:=wires) (a:=70) (b:=71) (n:=1) (m:=2) rfl pack70 (Ladder.pair (f:=wires) (a:=71) (b:=72) (n:=1) (m:=1) rfl pack71 pack72))) (Ladder.pair (f:=wires) (a:=73) (b:=76) (n:=3) (m:=4) rfl (Ladder.pair (f:=wires) (a:=73) (b:=74) (n:=1) (m:=2) rfl pack73 (Ladder.pair (f:=wires) (a:=74) (b:=75) (n:=1) (m:=1) rfl pack74 pack75)) (Ladder.pair (f:=wires) (a:=76) (b:=78) (n:=2) (m:=2) rfl (Ladder.pair (f:=wires) (a:=76) (b:=77) (n:=1) (m:=1) rfl pack76 pack77) (Ladder.pair (f:=wires) (a:=78) (b:=79) (n:=1) (m:=1) rfl pack78 pack79))))))

#print axioms complete
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
