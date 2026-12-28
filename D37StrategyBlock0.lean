module
public import D37StrategyTape

/-! Generated from the fixed list of 133 Lite profiles by Lite/Numbers. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman.Strategy
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

theorem step128 : Tape.Verified B L 128 :=
  Tape.Verified.more (a:=0) (n:=128) (Tape.none B L) (by decide +kernel)
theorem step256 : Tape.Verified B L 256 :=
  Tape.Verified.more (a:=128) (n:=128) step128 (by decide +kernel)
theorem step384 : Tape.Verified B L 384 :=
  Tape.Verified.more (a:=256) (n:=128) step256 (by decide +kernel)
theorem step512 : Tape.Verified B L 512 :=
  Tape.Verified.more (a:=384) (n:=128) step384 (by decide +kernel)
theorem step640 : Tape.Verified B L 640 :=
  Tape.Verified.more (a:=512) (n:=128) step512 (by decide +kernel)
theorem step768 : Tape.Verified B L 768 :=
  Tape.Verified.more (a:=640) (n:=128) step640 (by decide +kernel)
theorem step896 : Tape.Verified B L 896 :=
  Tape.Verified.more (a:=768) (n:=128) step768 (by decide +kernel)
theorem step1024 : Tape.Verified B L 1024 :=
  Tape.Verified.more (a:=896) (n:=128) step896 (by decide +kernel)
theorem step1152 : Tape.Verified B L 1152 :=
  Tape.Verified.more (a:=1024) (n:=128) step1024 (by decide +kernel)
theorem step1280 : Tape.Verified B L 1280 :=
  Tape.Verified.more (a:=1152) (n:=128) step1152 (by decide +kernel)
theorem step1408 : Tape.Verified B L 1408 :=
  Tape.Verified.more (a:=1280) (n:=128) step1280 (by decide +kernel)
theorem step1536 : Tape.Verified B L 1536 :=
  Tape.Verified.more (a:=1408) (n:=128) step1408 (by decide +kernel)
theorem step1664 : Tape.Verified B L 1664 :=
  Tape.Verified.more (a:=1536) (n:=128) step1536 (by decide +kernel)
theorem step1792 : Tape.Verified B L 1792 :=
  Tape.Verified.more (a:=1664) (n:=128) step1664 (by decide +kernel)
theorem step1920 : Tape.Verified B L 1920 :=
  Tape.Verified.more (a:=1792) (n:=128) step1792 (by decide +kernel)
theorem step2048 : Tape.Verified B L 2048 :=
  Tape.Verified.more (a:=1920) (n:=128) step1920 (by decide +kernel)
theorem step2176 : Tape.Verified B L 2176 :=
  Tape.Verified.more (a:=2048) (n:=128) step2048 (by decide +kernel)
theorem step2304 : Tape.Verified B L 2304 :=
  Tape.Verified.more (a:=2176) (n:=128) step2176 (by decide +kernel)
theorem step2432 : Tape.Verified B L 2432 :=
  Tape.Verified.more (a:=2304) (n:=128) step2304 (by decide +kernel)
theorem step2560 : Tape.Verified B L 2560 :=
  Tape.Verified.more (a:=2432) (n:=128) step2432 (by decide +kernel)
theorem step2688 : Tape.Verified B L 2688 :=
  Tape.Verified.more (a:=2560) (n:=128) step2560 (by decide +kernel)
theorem step2816 : Tape.Verified B L 2816 :=
  Tape.Verified.more (a:=2688) (n:=128) step2688 (by decide +kernel)
theorem step2944 : Tape.Verified B L 2944 :=
  Tape.Verified.more (a:=2816) (n:=128) step2816 (by decide +kernel)
theorem step3072 : Tape.Verified B L 3072 :=
  Tape.Verified.more (a:=2944) (n:=128) step2944 (by decide +kernel)
theorem step3200 : Tape.Verified B L 3200 :=
  Tape.Verified.more (a:=3072) (n:=128) step3072 (by decide +kernel)
theorem step3328 : Tape.Verified B L 3328 :=
  Tape.Verified.more (a:=3200) (n:=128) step3200 (by decide +kernel)
theorem step3456 : Tape.Verified B L 3456 :=
  Tape.Verified.more (a:=3328) (n:=128) step3328 (by decide +kernel)
theorem step3584 : Tape.Verified B L 3584 :=
  Tape.Verified.more (a:=3456) (n:=128) step3456 (by decide +kernel)
theorem step3712 : Tape.Verified B L 3712 :=
  Tape.Verified.more (a:=3584) (n:=128) step3584 (by decide +kernel)
theorem step3840 : Tape.Verified B L 3840 :=
  Tape.Verified.more (a:=3712) (n:=128) step3712 (by decide +kernel)
theorem step3968 : Tape.Verified B L 3968 :=
  Tape.Verified.more (a:=3840) (n:=128) step3840 (by decide +kernel)
theorem step4096 : Tape.Verified B L 4096 :=
  Tape.Verified.more (a:=3968) (n:=128) step3968 (by decide +kernel)
theorem step4224 : Tape.Verified B L 4224 :=
  Tape.Verified.more (a:=4096) (n:=128) step4096 (by decide +kernel)
theorem step4352 : Tape.Verified B L 4352 :=
  Tape.Verified.more (a:=4224) (n:=128) step4224 (by decide +kernel)
theorem step4480 : Tape.Verified B L 4480 :=
  Tape.Verified.more (a:=4352) (n:=128) step4352 (by decide +kernel)
theorem step4608 : Tape.Verified B L 4608 :=
  Tape.Verified.more (a:=4480) (n:=128) step4480 (by decide +kernel)
theorem step4736 : Tape.Verified B L 4736 :=
  Tape.Verified.more (a:=4608) (n:=128) step4608 (by decide +kernel)
theorem step4864 : Tape.Verified B L 4864 :=
  Tape.Verified.more (a:=4736) (n:=128) step4736 (by decide +kernel)
theorem step4992 : Tape.Verified B L 4992 :=
  Tape.Verified.more (a:=4864) (n:=128) step4864 (by decide +kernel)
theorem step5120 : Tape.Verified B L 5120 :=
  Tape.Verified.more (a:=4992) (n:=128) step4992 (by decide +kernel)
theorem step5248 : Tape.Verified B L 5248 :=
  Tape.Verified.more (a:=5120) (n:=128) step5120 (by decide +kernel)
theorem step5376 : Tape.Verified B L 5376 :=
  Tape.Verified.more (a:=5248) (n:=128) step5248 (by decide +kernel)
theorem step5504 : Tape.Verified B L 5504 :=
  Tape.Verified.more (a:=5376) (n:=128) step5376 (by decide +kernel)
theorem step5632 : Tape.Verified B L 5632 :=
  Tape.Verified.more (a:=5504) (n:=128) step5504 (by decide +kernel)
theorem step5760 : Tape.Verified B L 5760 :=
  Tape.Verified.more (a:=5632) (n:=128) step5632 (by decide +kernel)
theorem step5888 : Tape.Verified B L 5888 :=
  Tape.Verified.more (a:=5760) (n:=128) step5760 (by decide +kernel)
theorem step6016 : Tape.Verified B L 6016 :=
  Tape.Verified.more (a:=5888) (n:=128) step5888 (by decide +kernel)
theorem step6144 : Tape.Verified B L 6144 :=
  Tape.Verified.more (a:=6016) (n:=128) step6016 (by decide +kernel)
theorem step6272 : Tape.Verified B L 6272 :=
  Tape.Verified.more (a:=6144) (n:=128) step6144 (by decide +kernel)
theorem step6400 : Tape.Verified B L 6400 :=
  Tape.Verified.more (a:=6272) (n:=128) step6272 (by decide +kernel)
theorem step6528 : Tape.Verified B L 6528 :=
  Tape.Verified.more (a:=6400) (n:=128) step6400 (by decide +kernel)
theorem step6656 : Tape.Verified B L 6656 :=
  Tape.Verified.more (a:=6528) (n:=128) step6528 (by decide +kernel)
theorem step6784 : Tape.Verified B L 6784 :=
  Tape.Verified.more (a:=6656) (n:=128) step6656 (by decide +kernel)
theorem step6912 : Tape.Verified B L 6912 :=
  Tape.Verified.more (a:=6784) (n:=128) step6784 (by decide +kernel)
theorem step7040 : Tape.Verified B L 7040 :=
  Tape.Verified.more (a:=6912) (n:=128) step6912 (by decide +kernel)
theorem step7168 : Tape.Verified B L 7168 :=
  Tape.Verified.more (a:=7040) (n:=128) step7040 (by decide +kernel)
theorem step7296 : Tape.Verified B L 7296 :=
  Tape.Verified.more (a:=7168) (n:=128) step7168 (by decide +kernel)
theorem step7424 : Tape.Verified B L 7424 :=
  Tape.Verified.more (a:=7296) (n:=128) step7296 (by decide +kernel)
theorem step7552 : Tape.Verified B L 7552 :=
  Tape.Verified.more (a:=7424) (n:=128) step7424 (by decide +kernel)
theorem step7680 : Tape.Verified B L 7680 :=
  Tape.Verified.more (a:=7552) (n:=128) step7552 (by decide +kernel)
theorem step7808 : Tape.Verified B L 7808 :=
  Tape.Verified.more (a:=7680) (n:=128) step7680 (by decide +kernel)
theorem step7936 : Tape.Verified B L 7936 :=
  Tape.Verified.more (a:=7808) (n:=128) step7808 (by decide +kernel)
theorem step8064 : Tape.Verified B L 8064 :=
  Tape.Verified.more (a:=7936) (n:=128) step7936 (by decide +kernel)
theorem step8192 : Tape.Verified B L 8192 :=
  Tape.Verified.more (a:=8064) (n:=128) step8064 (by decide +kernel)

#print axioms step8192
end CollatzLocal.Narrow.DensityRoute.Port.Bellman.Strategy
end
