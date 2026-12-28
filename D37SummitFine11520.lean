module
public import D37LadderLimits
public import D37SummitData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)
theorem fineProof11520At11520 : Lite.pack (fineCheck widths 18 ledger) 11520 128 = true := by decide +kernel
theorem fineProof11520At11648 : Lite.pack (fineCheck widths 18 ledger) 11648 128 = true := by decide +kernel
theorem fineProof11520At11776 : Lite.pack (fineCheck widths 18 ledger) 11776 128 = true := by decide +kernel
theorem fineProof11520At11904 : Lite.pack (fineCheck widths 18 ledger) 11904 128 = true := by decide +kernel
theorem fineProof11520At12032 : Lite.pack (fineCheck widths 18 ledger) 12032 128 = true := by decide +kernel
theorem fineProof11520At12160 : Lite.pack (fineCheck widths 18 ledger) 12160 128 = true := by decide +kernel
theorem fineProof11520At12288 : Lite.pack (fineCheck widths 18 ledger) 12288 128 = true := by decide +kernel
theorem fineProof11520At12416 : Lite.pack (fineCheck widths 18 ledger) 12416 128 = true := by decide +kernel
theorem fineProof11520At12544 : Lite.pack (fineCheck widths 18 ledger) 12544 128 = true := by decide +kernel
theorem fineProof11520At12672 : Lite.pack (fineCheck widths 18 ledger) 12672 128 = true := by decide +kernel
theorem fineProof11520At12800 : Lite.pack (fineCheck widths 18 ledger) 12800 128 = true := by decide +kernel
theorem fineProof11520At12928 : Lite.pack (fineCheck widths 18 ledger) 12928 128 = true := by decide +kernel
theorem fineProof11520At13056 : Lite.pack (fineCheck widths 18 ledger) 13056 128 = true := by decide +kernel
theorem fineProof11520At13184 : Lite.pack (fineCheck widths 18 ledger) 13184 128 = true := by decide +kernel
theorem fineProof11520At13312 : Lite.pack (fineCheck widths 18 ledger) 13312 128 = true := by decide +kernel
theorem fineProof11520At13440 : Lite.pack (fineCheck widths 18 ledger) 13440 128 = true := by decide +kernel
theorem fineProof11520At13568 : Lite.pack (fineCheck widths 18 ledger) 13568 128 = true := by decide +kernel
theorem fineProof11520At13696 : Lite.pack (fineCheck widths 18 ledger) 13696 128 = true := by decide +kernel

theorem fineProof11520 : Lite.pack (fineCheck widths 18 ledger) 11520 2304 = true :=
  (pair (a:=11520) (b:=13696) (n:=2176) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=13568) (n:=2048) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=13440) (n:=1920) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=13312) (n:=1792) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=13184) (n:=1664) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=13056) (n:=1536) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=12928) (n:=1408) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=12800) (n:=1280) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=12672) (n:=1152) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=12544) (n:=1024) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=12416) (n:=896) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=12288) (n:=768) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=12160) (n:=640) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=12032) (n:=512) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=11904) (n:=384) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=11776) (n:=256) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=11520) (b:=11648) (n:=128) (m:=128) (f:=fineCheck widths 18 ledger) rfl fineProof11520At11520 fineProof11520At11648) fineProof11520At11776) fineProof11520At11904) fineProof11520At12032) fineProof11520At12160) fineProof11520At12288) fineProof11520At12416) fineProof11520At12544) fineProof11520At12672) fineProof11520At12800) fineProof11520At12928) fineProof11520At13056) fineProof11520At13184) fineProof11520At13312) fineProof11520At13440) fineProof11520At13568) fineProof11520At13696)

#print axioms fineProof11520
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
