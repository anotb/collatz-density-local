module
public import D37LadderLimits
public import D37SummitData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)
theorem fineProof16128At16128 : Lite.pack (fineCheck widths 18 ledger) 16128 128 = true := by decide +kernel
theorem fineProof16128At16256 : Lite.pack (fineCheck widths 18 ledger) 16256 128 = true := by decide +kernel
theorem fineProof16128At16384 : Lite.pack (fineCheck widths 18 ledger) 16384 128 = true := by decide +kernel
theorem fineProof16128At16512 : Lite.pack (fineCheck widths 18 ledger) 16512 128 = true := by decide +kernel
theorem fineProof16128At16640 : Lite.pack (fineCheck widths 18 ledger) 16640 128 = true := by decide +kernel
theorem fineProof16128At16768 : Lite.pack (fineCheck widths 18 ledger) 16768 128 = true := by decide +kernel
theorem fineProof16128At16896 : Lite.pack (fineCheck widths 18 ledger) 16896 128 = true := by decide +kernel
theorem fineProof16128At17024 : Lite.pack (fineCheck widths 18 ledger) 17024 128 = true := by decide +kernel
theorem fineProof16128At17152 : Lite.pack (fineCheck widths 18 ledger) 17152 128 = true := by decide +kernel
theorem fineProof16128At17280 : Lite.pack (fineCheck widths 18 ledger) 17280 128 = true := by decide +kernel
theorem fineProof16128At17408 : Lite.pack (fineCheck widths 18 ledger) 17408 128 = true := by decide +kernel
theorem fineProof16128At17536 : Lite.pack (fineCheck widths 18 ledger) 17536 128 = true := by decide +kernel
theorem fineProof16128At17664 : Lite.pack (fineCheck widths 18 ledger) 17664 128 = true := by decide +kernel
theorem fineProof16128At17792 : Lite.pack (fineCheck widths 18 ledger) 17792 128 = true := by decide +kernel
theorem fineProof16128At17920 : Lite.pack (fineCheck widths 18 ledger) 17920 128 = true := by decide +kernel
theorem fineProof16128At18048 : Lite.pack (fineCheck widths 18 ledger) 18048 128 = true := by decide +kernel
theorem fineProof16128At18176 : Lite.pack (fineCheck widths 18 ledger) 18176 128 = true := by decide +kernel
theorem fineProof16128At18304 : Lite.pack (fineCheck widths 18 ledger) 18304 128 = true := by decide +kernel

theorem fineProof16128 : Lite.pack (fineCheck widths 18 ledger) 16128 2304 = true :=
  (pair (a:=16128) (b:=18304) (n:=2176) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=18176) (n:=2048) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=18048) (n:=1920) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=17920) (n:=1792) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=17792) (n:=1664) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=17664) (n:=1536) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=17536) (n:=1408) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=17408) (n:=1280) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=17280) (n:=1152) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=17152) (n:=1024) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=17024) (n:=896) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=16896) (n:=768) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=16768) (n:=640) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=16640) (n:=512) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=16512) (n:=384) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=16384) (n:=256) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=16128) (b:=16256) (n:=128) (m:=128) (f:=fineCheck widths 18 ledger) rfl fineProof16128At16128 fineProof16128At16256) fineProof16128At16384) fineProof16128At16512) fineProof16128At16640) fineProof16128At16768) fineProof16128At16896) fineProof16128At17024) fineProof16128At17152) fineProof16128At17280) fineProof16128At17408) fineProof16128At17536) fineProof16128At17664) fineProof16128At17792) fineProof16128At17920) fineProof16128At18048) fineProof16128At18176) fineProof16128At18304)

#print axioms fineProof16128
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
