module
public import D37LadderLimits
public import D37SummitData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)
theorem fineProof13824At13824 : Lite.pack (fineCheck widths 18 ledger) 13824 128 = true := by decide +kernel
theorem fineProof13824At13952 : Lite.pack (fineCheck widths 18 ledger) 13952 128 = true := by decide +kernel
theorem fineProof13824At14080 : Lite.pack (fineCheck widths 18 ledger) 14080 128 = true := by decide +kernel
theorem fineProof13824At14208 : Lite.pack (fineCheck widths 18 ledger) 14208 128 = true := by decide +kernel
theorem fineProof13824At14336 : Lite.pack (fineCheck widths 18 ledger) 14336 128 = true := by decide +kernel
theorem fineProof13824At14464 : Lite.pack (fineCheck widths 18 ledger) 14464 128 = true := by decide +kernel
theorem fineProof13824At14592 : Lite.pack (fineCheck widths 18 ledger) 14592 128 = true := by decide +kernel
theorem fineProof13824At14720 : Lite.pack (fineCheck widths 18 ledger) 14720 128 = true := by decide +kernel
theorem fineProof13824At14848 : Lite.pack (fineCheck widths 18 ledger) 14848 128 = true := by decide +kernel
theorem fineProof13824At14976 : Lite.pack (fineCheck widths 18 ledger) 14976 128 = true := by decide +kernel
theorem fineProof13824At15104 : Lite.pack (fineCheck widths 18 ledger) 15104 128 = true := by decide +kernel
theorem fineProof13824At15232 : Lite.pack (fineCheck widths 18 ledger) 15232 128 = true := by decide +kernel
theorem fineProof13824At15360 : Lite.pack (fineCheck widths 18 ledger) 15360 128 = true := by decide +kernel
theorem fineProof13824At15488 : Lite.pack (fineCheck widths 18 ledger) 15488 128 = true := by decide +kernel
theorem fineProof13824At15616 : Lite.pack (fineCheck widths 18 ledger) 15616 128 = true := by decide +kernel
theorem fineProof13824At15744 : Lite.pack (fineCheck widths 18 ledger) 15744 128 = true := by decide +kernel
theorem fineProof13824At15872 : Lite.pack (fineCheck widths 18 ledger) 15872 128 = true := by decide +kernel
theorem fineProof13824At16000 : Lite.pack (fineCheck widths 18 ledger) 16000 128 = true := by decide +kernel

theorem fineProof13824 : Lite.pack (fineCheck widths 18 ledger) 13824 2304 = true :=
  (pair (a:=13824) (b:=16000) (n:=2176) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=15872) (n:=2048) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=15744) (n:=1920) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=15616) (n:=1792) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=15488) (n:=1664) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=15360) (n:=1536) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=15232) (n:=1408) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=15104) (n:=1280) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=14976) (n:=1152) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=14848) (n:=1024) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=14720) (n:=896) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=14592) (n:=768) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=14464) (n:=640) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=14336) (n:=512) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=14208) (n:=384) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=14080) (n:=256) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=13824) (b:=13952) (n:=128) (m:=128) (f:=fineCheck widths 18 ledger) rfl fineProof13824At13824 fineProof13824At13952) fineProof13824At14080) fineProof13824At14208) fineProof13824At14336) fineProof13824At14464) fineProof13824At14592) fineProof13824At14720) fineProof13824At14848) fineProof13824At14976) fineProof13824At15104) fineProof13824At15232) fineProof13824At15360) fineProof13824At15488) fineProof13824At15616) fineProof13824At15744) fineProof13824At15872) fineProof13824At16000)

#print axioms fineProof13824
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
