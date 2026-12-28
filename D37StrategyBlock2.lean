module
public import D37StrategyBlock1

/-! Generated from the fixed list of 133 Lite profiles by Lite/Numbers. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman.Strategy
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

theorem step16512 : Tape.Verified B L 16512 :=
  Tape.Verified.more (a:=16384) (n:=128) step16384 (by decide +kernel)
theorem step16640 : Tape.Verified B L 16640 :=
  Tape.Verified.more (a:=16512) (n:=128) step16512 (by decide +kernel)
theorem step16768 : Tape.Verified B L 16768 :=
  Tape.Verified.more (a:=16640) (n:=128) step16640 (by decide +kernel)
theorem step16896 : Tape.Verified B L 16896 :=
  Tape.Verified.more (a:=16768) (n:=128) step16768 (by decide +kernel)
theorem step17024 : Tape.Verified B L 17024 :=
  Tape.Verified.more (a:=16896) (n:=128) step16896 (by decide +kernel)
theorem step17152 : Tape.Verified B L 17152 :=
  Tape.Verified.more (a:=17024) (n:=128) step17024 (by decide +kernel)
theorem step17280 : Tape.Verified B L 17280 :=
  Tape.Verified.more (a:=17152) (n:=128) step17152 (by decide +kernel)
theorem step17408 : Tape.Verified B L 17408 :=
  Tape.Verified.more (a:=17280) (n:=128) step17280 (by decide +kernel)
theorem step17536 : Tape.Verified B L 17536 :=
  Tape.Verified.more (a:=17408) (n:=128) step17408 (by decide +kernel)
theorem step17664 : Tape.Verified B L 17664 :=
  Tape.Verified.more (a:=17536) (n:=128) step17536 (by decide +kernel)
theorem step17792 : Tape.Verified B L 17792 :=
  Tape.Verified.more (a:=17664) (n:=128) step17664 (by decide +kernel)
theorem step17920 : Tape.Verified B L 17920 :=
  Tape.Verified.more (a:=17792) (n:=128) step17792 (by decide +kernel)
theorem step18048 : Tape.Verified B L 18048 :=
  Tape.Verified.more (a:=17920) (n:=128) step17920 (by decide +kernel)
theorem step18176 : Tape.Verified B L 18176 :=
  Tape.Verified.more (a:=18048) (n:=128) step18048 (by decide +kernel)
theorem step18304 : Tape.Verified B L 18304 :=
  Tape.Verified.more (a:=18176) (n:=128) step18176 (by decide +kernel)
theorem step18432 : Tape.Verified B L 18432 :=
  Tape.Verified.more (a:=18304) (n:=128) step18304 (by decide +kernel)
theorem step18560 : Tape.Verified B L 18560 :=
  Tape.Verified.more (a:=18432) (n:=128) step18432 (by decide +kernel)
theorem step18688 : Tape.Verified B L 18688 :=
  Tape.Verified.more (a:=18560) (n:=128) step18560 (by decide +kernel)
theorem step18816 : Tape.Verified B L 18816 :=
  Tape.Verified.more (a:=18688) (n:=128) step18688 (by decide +kernel)
theorem step18944 : Tape.Verified B L 18944 :=
  Tape.Verified.more (a:=18816) (n:=128) step18816 (by decide +kernel)
theorem step19072 : Tape.Verified B L 19072 :=
  Tape.Verified.more (a:=18944) (n:=128) step18944 (by decide +kernel)
theorem step19200 : Tape.Verified B L 19200 :=
  Tape.Verified.more (a:=19072) (n:=128) step19072 (by decide +kernel)
theorem step19328 : Tape.Verified B L 19328 :=
  Tape.Verified.more (a:=19200) (n:=128) step19200 (by decide +kernel)
theorem step19456 : Tape.Verified B L 19456 :=
  Tape.Verified.more (a:=19328) (n:=128) step19328 (by decide +kernel)
theorem step19584 : Tape.Verified B L 19584 :=
  Tape.Verified.more (a:=19456) (n:=128) step19456 (by decide +kernel)
theorem step19712 : Tape.Verified B L 19712 :=
  Tape.Verified.more (a:=19584) (n:=128) step19584 (by decide +kernel)
theorem step19840 : Tape.Verified B L 19840 :=
  Tape.Verified.more (a:=19712) (n:=128) step19712 (by decide +kernel)
theorem step19968 : Tape.Verified B L 19968 :=
  Tape.Verified.more (a:=19840) (n:=128) step19840 (by decide +kernel)
theorem step20096 : Tape.Verified B L 20096 :=
  Tape.Verified.more (a:=19968) (n:=128) step19968 (by decide +kernel)
theorem step20224 : Tape.Verified B L 20224 :=
  Tape.Verified.more (a:=20096) (n:=128) step20096 (by decide +kernel)
theorem step20352 : Tape.Verified B L 20352 :=
  Tape.Verified.more (a:=20224) (n:=128) step20224 (by decide +kernel)
theorem step20480 : Tape.Verified B L 20480 :=
  Tape.Verified.more (a:=20352) (n:=128) step20352 (by decide +kernel)
theorem step20608 : Tape.Verified B L 20608 :=
  Tape.Verified.more (a:=20480) (n:=128) step20480 (by decide +kernel)
theorem step20736 : Tape.Verified B L 20736 :=
  Tape.Verified.more (a:=20608) (n:=128) step20608 (by decide +kernel)
theorem step20864 : Tape.Verified B L 20864 :=
  Tape.Verified.more (a:=20736) (n:=128) step20736 (by decide +kernel)
theorem step20992 : Tape.Verified B L 20992 :=
  Tape.Verified.more (a:=20864) (n:=128) step20864 (by decide +kernel)
theorem step21120 : Tape.Verified B L 21120 :=
  Tape.Verified.more (a:=20992) (n:=128) step20992 (by decide +kernel)
theorem step21248 : Tape.Verified B L 21248 :=
  Tape.Verified.more (a:=21120) (n:=128) step21120 (by decide +kernel)
theorem step21376 : Tape.Verified B L 21376 :=
  Tape.Verified.more (a:=21248) (n:=128) step21248 (by decide +kernel)
theorem step21504 : Tape.Verified B L 21504 :=
  Tape.Verified.more (a:=21376) (n:=128) step21376 (by decide +kernel)
theorem step21632 : Tape.Verified B L 21632 :=
  Tape.Verified.more (a:=21504) (n:=128) step21504 (by decide +kernel)
theorem step21760 : Tape.Verified B L 21760 :=
  Tape.Verified.more (a:=21632) (n:=128) step21632 (by decide +kernel)
theorem step21888 : Tape.Verified B L 21888 :=
  Tape.Verified.more (a:=21760) (n:=128) step21760 (by decide +kernel)
theorem step22016 : Tape.Verified B L 22016 :=
  Tape.Verified.more (a:=21888) (n:=128) step21888 (by decide +kernel)
theorem step22144 : Tape.Verified B L 22144 :=
  Tape.Verified.more (a:=22016) (n:=128) step22016 (by decide +kernel)
theorem step22272 : Tape.Verified B L 22272 :=
  Tape.Verified.more (a:=22144) (n:=128) step22144 (by decide +kernel)
theorem step22400 : Tape.Verified B L 22400 :=
  Tape.Verified.more (a:=22272) (n:=128) step22272 (by decide +kernel)
theorem step22528 : Tape.Verified B L 22528 :=
  Tape.Verified.more (a:=22400) (n:=128) step22400 (by decide +kernel)
theorem step22656 : Tape.Verified B L 22656 :=
  Tape.Verified.more (a:=22528) (n:=128) step22528 (by decide +kernel)
theorem step22784 : Tape.Verified B L 22784 :=
  Tape.Verified.more (a:=22656) (n:=128) step22656 (by decide +kernel)
theorem step22912 : Tape.Verified B L 22912 :=
  Tape.Verified.more (a:=22784) (n:=128) step22784 (by decide +kernel)
theorem step23040 : Tape.Verified B L 23040 :=
  Tape.Verified.more (a:=22912) (n:=128) step22912 (by decide +kernel)
theorem step23168 : Tape.Verified B L 23168 :=
  Tape.Verified.more (a:=23040) (n:=128) step23040 (by decide +kernel)
theorem step23296 : Tape.Verified B L 23296 :=
  Tape.Verified.more (a:=23168) (n:=128) step23168 (by decide +kernel)
theorem step23424 : Tape.Verified B L 23424 :=
  Tape.Verified.more (a:=23296) (n:=128) step23296 (by decide +kernel)
theorem step23552 : Tape.Verified B L 23552 :=
  Tape.Verified.more (a:=23424) (n:=128) step23424 (by decide +kernel)
theorem step23680 : Tape.Verified B L 23680 :=
  Tape.Verified.more (a:=23552) (n:=128) step23552 (by decide +kernel)
theorem step23808 : Tape.Verified B L 23808 :=
  Tape.Verified.more (a:=23680) (n:=128) step23680 (by decide +kernel)
theorem step23936 : Tape.Verified B L 23936 :=
  Tape.Verified.more (a:=23808) (n:=128) step23808 (by decide +kernel)
theorem step24064 : Tape.Verified B L 24064 :=
  Tape.Verified.more (a:=23936) (n:=128) step23936 (by decide +kernel)
theorem step24192 : Tape.Verified B L 24192 :=
  Tape.Verified.more (a:=24064) (n:=128) step24064 (by decide +kernel)
theorem step24320 : Tape.Verified B L 24320 :=
  Tape.Verified.more (a:=24192) (n:=128) step24192 (by decide +kernel)
theorem step24448 : Tape.Verified B L 24448 :=
  Tape.Verified.more (a:=24320) (n:=128) step24320 (by decide +kernel)
theorem step24576 : Tape.Verified B L 24576 :=
  Tape.Verified.more (a:=24448) (n:=128) step24448 (by decide +kernel)

#print axioms step24576
end CollatzLocal.Narrow.DensityRoute.Port.Bellman.Strategy
end
