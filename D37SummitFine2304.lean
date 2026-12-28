module
public import D37LadderLimits
public import D37SummitData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)
theorem fineProof2304At2304 : Lite.pack (fineCheck widths 18 ledger) 2304 128 = true := by decide +kernel
theorem fineProof2304At2432 : Lite.pack (fineCheck widths 18 ledger) 2432 128 = true := by decide +kernel
theorem fineProof2304At2560 : Lite.pack (fineCheck widths 18 ledger) 2560 128 = true := by decide +kernel
theorem fineProof2304At2688 : Lite.pack (fineCheck widths 18 ledger) 2688 128 = true := by decide +kernel
theorem fineProof2304At2816 : Lite.pack (fineCheck widths 18 ledger) 2816 128 = true := by decide +kernel
theorem fineProof2304At2944 : Lite.pack (fineCheck widths 18 ledger) 2944 128 = true := by decide +kernel
theorem fineProof2304At3072 : Lite.pack (fineCheck widths 18 ledger) 3072 128 = true := by decide +kernel
theorem fineProof2304At3200 : Lite.pack (fineCheck widths 18 ledger) 3200 128 = true := by decide +kernel
theorem fineProof2304At3328 : Lite.pack (fineCheck widths 18 ledger) 3328 128 = true := by decide +kernel
theorem fineProof2304At3456 : Lite.pack (fineCheck widths 18 ledger) 3456 128 = true := by decide +kernel
theorem fineProof2304At3584 : Lite.pack (fineCheck widths 18 ledger) 3584 128 = true := by decide +kernel
theorem fineProof2304At3712 : Lite.pack (fineCheck widths 18 ledger) 3712 128 = true := by decide +kernel
theorem fineProof2304At3840 : Lite.pack (fineCheck widths 18 ledger) 3840 128 = true := by decide +kernel
theorem fineProof2304At3968 : Lite.pack (fineCheck widths 18 ledger) 3968 128 = true := by decide +kernel
theorem fineProof2304At4096 : Lite.pack (fineCheck widths 18 ledger) 4096 128 = true := by decide +kernel
theorem fineProof2304At4224 : Lite.pack (fineCheck widths 18 ledger) 4224 128 = true := by decide +kernel
theorem fineProof2304At4352 : Lite.pack (fineCheck widths 18 ledger) 4352 128 = true := by decide +kernel
theorem fineProof2304At4480 : Lite.pack (fineCheck widths 18 ledger) 4480 128 = true := by decide +kernel

theorem fineProof2304 : Lite.pack (fineCheck widths 18 ledger) 2304 2304 = true :=
  (pair (a:=2304) (b:=4480) (n:=2176) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=4352) (n:=2048) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=4224) (n:=1920) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=4096) (n:=1792) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=3968) (n:=1664) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=3840) (n:=1536) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=3712) (n:=1408) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=3584) (n:=1280) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=3456) (n:=1152) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=3328) (n:=1024) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=3200) (n:=896) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=3072) (n:=768) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=2944) (n:=640) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=2816) (n:=512) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=2688) (n:=384) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=2560) (n:=256) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=2304) (b:=2432) (n:=128) (m:=128) (f:=fineCheck widths 18 ledger) rfl fineProof2304At2304 fineProof2304At2432) fineProof2304At2560) fineProof2304At2688) fineProof2304At2816) fineProof2304At2944) fineProof2304At3072) fineProof2304At3200) fineProof2304At3328) fineProof2304At3456) fineProof2304At3584) fineProof2304At3712) fineProof2304At3840) fineProof2304At3968) fineProof2304At4096) fineProof2304At4224) fineProof2304At4352) fineProof2304At4480)

#print axioms fineProof2304
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
