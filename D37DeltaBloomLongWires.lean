module
public import D37DeltaBloomLongCards

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem longSoundAt0 : Lite.pack longWire 0 1 = true := by decide +kernel
theorem longSoundAt1 : Lite.pack longWire 1 1 = true := by decide +kernel
theorem longSoundAt2 : Lite.pack longWire 2 1 = true := by decide +kernel
theorem longSoundAt3 : Lite.pack longWire 3 1 = true := by decide +kernel
theorem longSoundAt4 : Lite.pack longWire 4 1 = true := by decide +kernel
theorem longSoundAt5 : Lite.pack longWire 5 1 = true := by decide +kernel
theorem longSoundAt6 : Lite.pack longWire 6 1 = true := by decide +kernel
theorem longSoundAt7 : Lite.pack longWire 7 1 = true := by decide +kernel
theorem longSoundAt8 : Lite.pack longWire 8 1 = true := by decide +kernel
theorem longSoundAt9 : Lite.pack longWire 9 1 = true := by decide +kernel
theorem longSoundAt10 : Lite.pack longWire 10 1 = true := by decide +kernel
theorem longSoundAt11 : Lite.pack longWire 11 1 = true := by decide +kernel
theorem longSoundAt12 : Lite.pack longWire 12 1 = true := by decide +kernel
theorem longSoundAt13 : Lite.pack longWire 13 1 = true := by decide +kernel
theorem longSoundAt14 : Lite.pack longWire 14 1 = true := by decide +kernel
theorem longSoundAt15 : Lite.pack longWire 15 1 = true := by decide +kernel
theorem longSoundAt16 : Lite.pack longWire 16 1 = true := by decide +kernel
theorem longSoundAt17 : Lite.pack longWire 17 1 = true := by decide +kernel
theorem longSoundAt18 : Lite.pack longWire 18 1 = true := by decide +kernel
theorem longSoundAt19 : Lite.pack longWire 19 1 = true := by decide +kernel
theorem longSoundAt20 : Lite.pack longWire 20 1 = true := by decide +kernel
theorem longSoundAt21 : Lite.pack longWire 21 1 = true := by decide +kernel
theorem longSoundAt22 : Lite.pack longWire 22 1 = true := by decide +kernel
theorem longSoundAt23 : Lite.pack longWire 23 1 = true := by decide +kernel
theorem longSoundAt24 : Lite.pack longWire 24 1 = true := by decide +kernel
theorem longSoundAt25 : Lite.pack longWire 25 1 = true := by decide +kernel
theorem longSoundAt26 : Lite.pack longWire 26 1 = true := by decide +kernel
theorem longSoundAt27 : Lite.pack longWire 27 1 = true := by decide +kernel
theorem longSoundAt28 : Lite.pack longWire 28 1 = true := by decide +kernel
theorem longSoundAt29 : Lite.pack longWire 29 1 = true := by decide +kernel
theorem longSoundAt30 : Lite.pack longWire 30 1 = true := by decide +kernel
theorem longSoundAt31 : Lite.pack longWire 31 1 = true := by decide +kernel
theorem longSoundAt32 : Lite.pack longWire 32 1 = true := by decide +kernel
theorem longSoundAt33 : Lite.pack longWire 33 1 = true := by decide +kernel
theorem longSoundAt34 : Lite.pack longWire 34 1 = true := by decide +kernel
theorem longSoundAt35 : Lite.pack longWire 35 1 = true := by decide +kernel
theorem longSoundAt36 : Lite.pack longWire 36 1 = true := by decide +kernel
theorem longSoundAt37 : Lite.pack longWire 37 1 = true := by decide +kernel
theorem longSoundAt38 : Lite.pack longWire 38 1 = true := by decide +kernel
theorem longSoundAt39 : Lite.pack longWire 39 1 = true := by decide +kernel
theorem longSoundAt40 : Lite.pack longWire 40 1 = true := by decide +kernel
theorem longSoundAt41 : Lite.pack longWire 41 1 = true := by decide +kernel
theorem longSoundAt42 : Lite.pack longWire 42 1 = true := by decide +kernel
theorem longSoundAt43 : Lite.pack longWire 43 1 = true := by decide +kernel
theorem longSoundAt44 : Lite.pack longWire 44 1 = true := by decide +kernel
theorem longSoundAt45 : Lite.pack longWire 45 1 = true := by decide +kernel
theorem longSoundAt46 : Lite.pack longWire 46 1 = true := by decide +kernel
theorem longSoundAt47 : Lite.pack longWire 47 1 = true := by decide +kernel
theorem longSoundAt48 : Lite.pack longWire 48 1 = true := by decide +kernel
theorem longSoundAt49 : Lite.pack longWire 49 1 = true := by decide +kernel
theorem longSoundAt50 : Lite.pack longWire 50 1 = true := by decide +kernel
theorem longSoundAt51 : Lite.pack longWire 51 1 = true := by decide +kernel
theorem longSoundAt52 : Lite.pack longWire 52 1 = true := by decide +kernel
theorem longSoundAt53 : Lite.pack longWire 53 1 = true := by decide +kernel
theorem longSoundAt54 : Lite.pack longWire 54 1 = true := by decide +kernel
theorem longSoundAt55 : Lite.pack longWire 55 1 = true := by decide +kernel
theorem longSoundAt56 : Lite.pack longWire 56 1 = true := by decide +kernel
theorem longSoundAt57 : Lite.pack longWire 57 1 = true := by decide +kernel
theorem longSoundAt58 : Lite.pack longWire 58 1 = true := by decide +kernel
theorem longSoundAt59 : Lite.pack longWire 59 1 = true := by decide +kernel
theorem longSoundAt60 : Lite.pack longWire 60 1 = true := by decide +kernel
theorem longSoundAt61 : Lite.pack longWire 61 1 = true := by decide +kernel
theorem longSoundAt62 : Lite.pack longWire 62 1 = true := by decide +kernel
theorem longSoundAt63 : Lite.pack longWire 63 1 = true := by decide +kernel
theorem longSoundAt64 : Lite.pack longWire 64 1 = true := by decide +kernel
theorem longSoundAt65 : Lite.pack longWire 65 1 = true := by decide +kernel
theorem longSoundAt66 : Lite.pack longWire 66 1 = true := by decide +kernel
theorem longSoundAt67 : Lite.pack longWire 67 1 = true := by decide +kernel
theorem longSoundAt68 : Lite.pack longWire 68 1 = true := by decide +kernel

theorem longSound : Lite.pack longWire 0 69 = true :=
  (Ladder.pair (f:=longWire) (a:=0) (b:=64) (n:=64) (m:=5) rfl (Ladder.pair (f:=longWire) (a:=0) (b:=32) (n:=32) (m:=32) rfl (Ladder.pair (f:=longWire) (a:=0) (b:=16) (n:=16) (m:=16) rfl (Ladder.pair (f:=longWire) (a:=0) (b:=8) (n:=8) (m:=8) rfl (Ladder.pair (f:=longWire) (a:=0) (b:=4) (n:=4) (m:=4) rfl (Ladder.pair (f:=longWire) (a:=0) (b:=2) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=0) (b:=1) (n:=1) (m:=1) rfl longSoundAt0 longSoundAt1) (Ladder.pair (f:=longWire) (a:=2) (b:=3) (n:=1) (m:=1) rfl longSoundAt2 longSoundAt3)) (Ladder.pair (f:=longWire) (a:=4) (b:=6) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=4) (b:=5) (n:=1) (m:=1) rfl longSoundAt4 longSoundAt5) (Ladder.pair (f:=longWire) (a:=6) (b:=7) (n:=1) (m:=1) rfl longSoundAt6 longSoundAt7))) (Ladder.pair (f:=longWire) (a:=8) (b:=12) (n:=4) (m:=4) rfl (Ladder.pair (f:=longWire) (a:=8) (b:=10) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=8) (b:=9) (n:=1) (m:=1) rfl longSoundAt8 longSoundAt9) (Ladder.pair (f:=longWire) (a:=10) (b:=11) (n:=1) (m:=1) rfl longSoundAt10 longSoundAt11)) (Ladder.pair (f:=longWire) (a:=12) (b:=14) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=12) (b:=13) (n:=1) (m:=1) rfl longSoundAt12 longSoundAt13) (Ladder.pair (f:=longWire) (a:=14) (b:=15) (n:=1) (m:=1) rfl longSoundAt14 longSoundAt15)))) (Ladder.pair (f:=longWire) (a:=16) (b:=24) (n:=8) (m:=8) rfl (Ladder.pair (f:=longWire) (a:=16) (b:=20) (n:=4) (m:=4) rfl (Ladder.pair (f:=longWire) (a:=16) (b:=18) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=16) (b:=17) (n:=1) (m:=1) rfl longSoundAt16 longSoundAt17) (Ladder.pair (f:=longWire) (a:=18) (b:=19) (n:=1) (m:=1) rfl longSoundAt18 longSoundAt19)) (Ladder.pair (f:=longWire) (a:=20) (b:=22) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=20) (b:=21) (n:=1) (m:=1) rfl longSoundAt20 longSoundAt21) (Ladder.pair (f:=longWire) (a:=22) (b:=23) (n:=1) (m:=1) rfl longSoundAt22 longSoundAt23))) (Ladder.pair (f:=longWire) (a:=24) (b:=28) (n:=4) (m:=4) rfl (Ladder.pair (f:=longWire) (a:=24) (b:=26) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=24) (b:=25) (n:=1) (m:=1) rfl longSoundAt24 longSoundAt25) (Ladder.pair (f:=longWire) (a:=26) (b:=27) (n:=1) (m:=1) rfl longSoundAt26 longSoundAt27)) (Ladder.pair (f:=longWire) (a:=28) (b:=30) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=28) (b:=29) (n:=1) (m:=1) rfl longSoundAt28 longSoundAt29) (Ladder.pair (f:=longWire) (a:=30) (b:=31) (n:=1) (m:=1) rfl longSoundAt30 longSoundAt31))))) (Ladder.pair (f:=longWire) (a:=32) (b:=48) (n:=16) (m:=16) rfl (Ladder.pair (f:=longWire) (a:=32) (b:=40) (n:=8) (m:=8) rfl (Ladder.pair (f:=longWire) (a:=32) (b:=36) (n:=4) (m:=4) rfl (Ladder.pair (f:=longWire) (a:=32) (b:=34) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=32) (b:=33) (n:=1) (m:=1) rfl longSoundAt32 longSoundAt33) (Ladder.pair (f:=longWire) (a:=34) (b:=35) (n:=1) (m:=1) rfl longSoundAt34 longSoundAt35)) (Ladder.pair (f:=longWire) (a:=36) (b:=38) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=36) (b:=37) (n:=1) (m:=1) rfl longSoundAt36 longSoundAt37) (Ladder.pair (f:=longWire) (a:=38) (b:=39) (n:=1) (m:=1) rfl longSoundAt38 longSoundAt39))) (Ladder.pair (f:=longWire) (a:=40) (b:=44) (n:=4) (m:=4) rfl (Ladder.pair (f:=longWire) (a:=40) (b:=42) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=40) (b:=41) (n:=1) (m:=1) rfl longSoundAt40 longSoundAt41) (Ladder.pair (f:=longWire) (a:=42) (b:=43) (n:=1) (m:=1) rfl longSoundAt42 longSoundAt43)) (Ladder.pair (f:=longWire) (a:=44) (b:=46) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=44) (b:=45) (n:=1) (m:=1) rfl longSoundAt44 longSoundAt45) (Ladder.pair (f:=longWire) (a:=46) (b:=47) (n:=1) (m:=1) rfl longSoundAt46 longSoundAt47)))) (Ladder.pair (f:=longWire) (a:=48) (b:=56) (n:=8) (m:=8) rfl (Ladder.pair (f:=longWire) (a:=48) (b:=52) (n:=4) (m:=4) rfl (Ladder.pair (f:=longWire) (a:=48) (b:=50) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=48) (b:=49) (n:=1) (m:=1) rfl longSoundAt48 longSoundAt49) (Ladder.pair (f:=longWire) (a:=50) (b:=51) (n:=1) (m:=1) rfl longSoundAt50 longSoundAt51)) (Ladder.pair (f:=longWire) (a:=52) (b:=54) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=52) (b:=53) (n:=1) (m:=1) rfl longSoundAt52 longSoundAt53) (Ladder.pair (f:=longWire) (a:=54) (b:=55) (n:=1) (m:=1) rfl longSoundAt54 longSoundAt55))) (Ladder.pair (f:=longWire) (a:=56) (b:=60) (n:=4) (m:=4) rfl (Ladder.pair (f:=longWire) (a:=56) (b:=58) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=56) (b:=57) (n:=1) (m:=1) rfl longSoundAt56 longSoundAt57) (Ladder.pair (f:=longWire) (a:=58) (b:=59) (n:=1) (m:=1) rfl longSoundAt58 longSoundAt59)) (Ladder.pair (f:=longWire) (a:=60) (b:=62) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=60) (b:=61) (n:=1) (m:=1) rfl longSoundAt60 longSoundAt61) (Ladder.pair (f:=longWire) (a:=62) (b:=63) (n:=1) (m:=1) rfl longSoundAt62 longSoundAt63)))))) (Ladder.pair (f:=longWire) (a:=64) (b:=68) (n:=4) (m:=1) rfl (Ladder.pair (f:=longWire) (a:=64) (b:=66) (n:=2) (m:=2) rfl (Ladder.pair (f:=longWire) (a:=64) (b:=65) (n:=1) (m:=1) rfl longSoundAt64 longSoundAt65) (Ladder.pair (f:=longWire) (a:=66) (b:=67) (n:=1) (m:=1) rfl longSoundAt66 longSoundAt67)) longSoundAt68))

#print axioms longSound

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
