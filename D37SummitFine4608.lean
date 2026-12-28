module
public import D37LadderLimits
public import D37SummitData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)
theorem fineProof4608At4608 : Lite.pack (fineCheck widths 18 ledger) 4608 128 = true := by decide +kernel
theorem fineProof4608At4736 : Lite.pack (fineCheck widths 18 ledger) 4736 128 = true := by decide +kernel
theorem fineProof4608At4864 : Lite.pack (fineCheck widths 18 ledger) 4864 128 = true := by decide +kernel
theorem fineProof4608At4992 : Lite.pack (fineCheck widths 18 ledger) 4992 128 = true := by decide +kernel
theorem fineProof4608At5120 : Lite.pack (fineCheck widths 18 ledger) 5120 128 = true := by decide +kernel
theorem fineProof4608At5248 : Lite.pack (fineCheck widths 18 ledger) 5248 128 = true := by decide +kernel
theorem fineProof4608At5376 : Lite.pack (fineCheck widths 18 ledger) 5376 128 = true := by decide +kernel
theorem fineProof4608At5504 : Lite.pack (fineCheck widths 18 ledger) 5504 128 = true := by decide +kernel
theorem fineProof4608At5632 : Lite.pack (fineCheck widths 18 ledger) 5632 128 = true := by decide +kernel
theorem fineProof4608At5760 : Lite.pack (fineCheck widths 18 ledger) 5760 128 = true := by decide +kernel
theorem fineProof4608At5888 : Lite.pack (fineCheck widths 18 ledger) 5888 128 = true := by decide +kernel
theorem fineProof4608At6016 : Lite.pack (fineCheck widths 18 ledger) 6016 128 = true := by decide +kernel
theorem fineProof4608At6144 : Lite.pack (fineCheck widths 18 ledger) 6144 128 = true := by decide +kernel
theorem fineProof4608At6272 : Lite.pack (fineCheck widths 18 ledger) 6272 128 = true := by decide +kernel
theorem fineProof4608At6400 : Lite.pack (fineCheck widths 18 ledger) 6400 128 = true := by decide +kernel
theorem fineProof4608At6528 : Lite.pack (fineCheck widths 18 ledger) 6528 128 = true := by decide +kernel
theorem fineProof4608At6656 : Lite.pack (fineCheck widths 18 ledger) 6656 128 = true := by decide +kernel
theorem fineProof4608At6784 : Lite.pack (fineCheck widths 18 ledger) 6784 128 = true := by decide +kernel

theorem fineProof4608 : Lite.pack (fineCheck widths 18 ledger) 4608 2304 = true :=
  (pair (a:=4608) (b:=6784) (n:=2176) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=6656) (n:=2048) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=6528) (n:=1920) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=6400) (n:=1792) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=6272) (n:=1664) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=6144) (n:=1536) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=6016) (n:=1408) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=5888) (n:=1280) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=5760) (n:=1152) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=5632) (n:=1024) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=5504) (n:=896) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=5376) (n:=768) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=5248) (n:=640) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=5120) (n:=512) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=4992) (n:=384) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=4864) (n:=256) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=4608) (b:=4736) (n:=128) (m:=128) (f:=fineCheck widths 18 ledger) rfl fineProof4608At4608 fineProof4608At4736) fineProof4608At4864) fineProof4608At4992) fineProof4608At5120) fineProof4608At5248) fineProof4608At5376) fineProof4608At5504) fineProof4608At5632) fineProof4608At5760) fineProof4608At5888) fineProof4608At6016) fineProof4608At6144) fineProof4608At6272) fineProof4608At6400) fineProof4608At6528) fineProof4608At6656) fineProof4608At6784)

#print axioms fineProof4608
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
