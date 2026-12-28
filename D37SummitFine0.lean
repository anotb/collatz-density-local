module
public import D37LadderLimits
public import D37SummitData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)
theorem fineProof0At0 : Lite.pack (fineCheck widths 18 ledger) 0 128 = true := by decide +kernel
theorem fineProof0At128 : Lite.pack (fineCheck widths 18 ledger) 128 128 = true := by decide +kernel
theorem fineProof0At256 : Lite.pack (fineCheck widths 18 ledger) 256 128 = true := by decide +kernel
theorem fineProof0At384 : Lite.pack (fineCheck widths 18 ledger) 384 128 = true := by decide +kernel
theorem fineProof0At512 : Lite.pack (fineCheck widths 18 ledger) 512 128 = true := by decide +kernel
theorem fineProof0At640 : Lite.pack (fineCheck widths 18 ledger) 640 128 = true := by decide +kernel
theorem fineProof0At768 : Lite.pack (fineCheck widths 18 ledger) 768 128 = true := by decide +kernel
theorem fineProof0At896 : Lite.pack (fineCheck widths 18 ledger) 896 128 = true := by decide +kernel
theorem fineProof0At1024 : Lite.pack (fineCheck widths 18 ledger) 1024 128 = true := by decide +kernel
theorem fineProof0At1152 : Lite.pack (fineCheck widths 18 ledger) 1152 128 = true := by decide +kernel
theorem fineProof0At1280 : Lite.pack (fineCheck widths 18 ledger) 1280 128 = true := by decide +kernel
theorem fineProof0At1408 : Lite.pack (fineCheck widths 18 ledger) 1408 128 = true := by decide +kernel
theorem fineProof0At1536 : Lite.pack (fineCheck widths 18 ledger) 1536 128 = true := by decide +kernel
theorem fineProof0At1664 : Lite.pack (fineCheck widths 18 ledger) 1664 128 = true := by decide +kernel
theorem fineProof0At1792 : Lite.pack (fineCheck widths 18 ledger) 1792 128 = true := by decide +kernel
theorem fineProof0At1920 : Lite.pack (fineCheck widths 18 ledger) 1920 128 = true := by decide +kernel
theorem fineProof0At2048 : Lite.pack (fineCheck widths 18 ledger) 2048 128 = true := by decide +kernel
theorem fineProof0At2176 : Lite.pack (fineCheck widths 18 ledger) 2176 128 = true := by decide +kernel

theorem fineProof0 : Lite.pack (fineCheck widths 18 ledger) 0 2304 = true :=
  (pair (a:=0) (b:=2176) (n:=2176) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=2048) (n:=2048) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=1920) (n:=1920) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=1792) (n:=1792) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=1664) (n:=1664) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=1536) (n:=1536) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=1408) (n:=1408) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=1280) (n:=1280) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=1152) (n:=1152) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=1024) (n:=1024) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=896) (n:=896) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=768) (n:=768) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=640) (n:=640) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=512) (n:=512) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=384) (n:=384) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=256) (n:=256) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=128) (n:=128) (m:=128) (f:=fineCheck widths 18 ledger) rfl fineProof0At0 fineProof0At128) fineProof0At256) fineProof0At384) fineProof0At512) fineProof0At640) fineProof0At768) fineProof0At896) fineProof0At1024) fineProof0At1152) fineProof0At1280) fineProof0At1408) fineProof0At1536) fineProof0At1664) fineProof0At1792) fineProof0At1920) fineProof0At2048) fineProof0At2176)

#print axioms fineProof0
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
