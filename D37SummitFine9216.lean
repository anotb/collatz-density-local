module
public import D37LadderLimits
public import D37SummitData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)
theorem fineProof9216At9216 : Lite.pack (fineCheck widths 18 ledger) 9216 128 = true := by decide +kernel
theorem fineProof9216At9344 : Lite.pack (fineCheck widths 18 ledger) 9344 128 = true := by decide +kernel
theorem fineProof9216At9472 : Lite.pack (fineCheck widths 18 ledger) 9472 128 = true := by decide +kernel
theorem fineProof9216At9600 : Lite.pack (fineCheck widths 18 ledger) 9600 128 = true := by decide +kernel
theorem fineProof9216At9728 : Lite.pack (fineCheck widths 18 ledger) 9728 128 = true := by decide +kernel
theorem fineProof9216At9856 : Lite.pack (fineCheck widths 18 ledger) 9856 128 = true := by decide +kernel
theorem fineProof9216At9984 : Lite.pack (fineCheck widths 18 ledger) 9984 128 = true := by decide +kernel
theorem fineProof9216At10112 : Lite.pack (fineCheck widths 18 ledger) 10112 128 = true := by decide +kernel
theorem fineProof9216At10240 : Lite.pack (fineCheck widths 18 ledger) 10240 128 = true := by decide +kernel
theorem fineProof9216At10368 : Lite.pack (fineCheck widths 18 ledger) 10368 128 = true := by decide +kernel
theorem fineProof9216At10496 : Lite.pack (fineCheck widths 18 ledger) 10496 128 = true := by decide +kernel
theorem fineProof9216At10624 : Lite.pack (fineCheck widths 18 ledger) 10624 128 = true := by decide +kernel
theorem fineProof9216At10752 : Lite.pack (fineCheck widths 18 ledger) 10752 128 = true := by decide +kernel
theorem fineProof9216At10880 : Lite.pack (fineCheck widths 18 ledger) 10880 128 = true := by decide +kernel
theorem fineProof9216At11008 : Lite.pack (fineCheck widths 18 ledger) 11008 128 = true := by decide +kernel
theorem fineProof9216At11136 : Lite.pack (fineCheck widths 18 ledger) 11136 128 = true := by decide +kernel
theorem fineProof9216At11264 : Lite.pack (fineCheck widths 18 ledger) 11264 128 = true := by decide +kernel
theorem fineProof9216At11392 : Lite.pack (fineCheck widths 18 ledger) 11392 128 = true := by decide +kernel

theorem fineProof9216 : Lite.pack (fineCheck widths 18 ledger) 9216 2304 = true :=
  (pair (a:=9216) (b:=11392) (n:=2176) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=11264) (n:=2048) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=11136) (n:=1920) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=11008) (n:=1792) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=10880) (n:=1664) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=10752) (n:=1536) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=10624) (n:=1408) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=10496) (n:=1280) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=10368) (n:=1152) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=10240) (n:=1024) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=10112) (n:=896) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=9984) (n:=768) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=9856) (n:=640) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=9728) (n:=512) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=9600) (n:=384) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=9472) (n:=256) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=9216) (b:=9344) (n:=128) (m:=128) (f:=fineCheck widths 18 ledger) rfl fineProof9216At9216 fineProof9216At9344) fineProof9216At9472) fineProof9216At9600) fineProof9216At9728) fineProof9216At9856) fineProof9216At9984) fineProof9216At10112) fineProof9216At10240) fineProof9216At10368) fineProof9216At10496) fineProof9216At10624) fineProof9216At10752) fineProof9216At10880) fineProof9216At11008) fineProof9216At11136) fineProof9216At11264) fineProof9216At11392)

#print axioms fineProof9216
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
