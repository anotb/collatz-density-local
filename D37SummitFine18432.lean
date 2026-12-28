module
public import D37LadderLimits
public import D37SummitData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)
theorem fineProof18432At18432 : Lite.pack (fineCheck widths 18 ledger) 18432 128 = true := by decide +kernel
theorem fineProof18432At18560 : Lite.pack (fineCheck widths 18 ledger) 18560 128 = true := by decide +kernel
theorem fineProof18432At18688 : Lite.pack (fineCheck widths 18 ledger) 18688 128 = true := by decide +kernel
theorem fineProof18432At18816 : Lite.pack (fineCheck widths 18 ledger) 18816 128 = true := by decide +kernel
theorem fineProof18432At18944 : Lite.pack (fineCheck widths 18 ledger) 18944 66 = true := by decide +kernel

theorem fineProof18432 : Lite.pack (fineCheck widths 18 ledger) 18432 578 = true :=
  (pair (a:=18432) (b:=18944) (n:=512) (m:=66) (f:=fineCheck widths 18 ledger) rfl (pair (a:=18432) (b:=18816) (n:=384) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=18432) (b:=18688) (n:=256) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=18432) (b:=18560) (n:=128) (m:=128) (f:=fineCheck widths 18 ledger) rfl fineProof18432At18432 fineProof18432At18560) fineProof18432At18688) fineProof18432At18816) fineProof18432At18944)

#print axioms fineProof18432
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
