module
public import D37LadderLimits
public import D37SummitData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)
theorem fineProof6912At6912 : Lite.pack (fineCheck widths 18 ledger) 6912 128 = true := by decide +kernel
theorem fineProof6912At7040 : Lite.pack (fineCheck widths 18 ledger) 7040 128 = true := by decide +kernel
theorem fineProof6912At7168 : Lite.pack (fineCheck widths 18 ledger) 7168 128 = true := by decide +kernel
theorem fineProof6912At7296 : Lite.pack (fineCheck widths 18 ledger) 7296 128 = true := by decide +kernel
theorem fineProof6912At7424 : Lite.pack (fineCheck widths 18 ledger) 7424 128 = true := by decide +kernel
theorem fineProof6912At7552 : Lite.pack (fineCheck widths 18 ledger) 7552 128 = true := by decide +kernel
theorem fineProof6912At7680 : Lite.pack (fineCheck widths 18 ledger) 7680 128 = true := by decide +kernel
theorem fineProof6912At7808 : Lite.pack (fineCheck widths 18 ledger) 7808 128 = true := by decide +kernel
theorem fineProof6912At7936 : Lite.pack (fineCheck widths 18 ledger) 7936 128 = true := by decide +kernel
theorem fineProof6912At8064 : Lite.pack (fineCheck widths 18 ledger) 8064 128 = true := by decide +kernel
theorem fineProof6912At8192 : Lite.pack (fineCheck widths 18 ledger) 8192 128 = true := by decide +kernel
theorem fineProof6912At8320 : Lite.pack (fineCheck widths 18 ledger) 8320 128 = true := by decide +kernel
theorem fineProof6912At8448 : Lite.pack (fineCheck widths 18 ledger) 8448 128 = true := by decide +kernel
theorem fineProof6912At8576 : Lite.pack (fineCheck widths 18 ledger) 8576 128 = true := by decide +kernel
theorem fineProof6912At8704 : Lite.pack (fineCheck widths 18 ledger) 8704 128 = true := by decide +kernel
theorem fineProof6912At8832 : Lite.pack (fineCheck widths 18 ledger) 8832 128 = true := by decide +kernel
theorem fineProof6912At8960 : Lite.pack (fineCheck widths 18 ledger) 8960 128 = true := by decide +kernel
theorem fineProof6912At9088 : Lite.pack (fineCheck widths 18 ledger) 9088 128 = true := by decide +kernel

theorem fineProof6912 : Lite.pack (fineCheck widths 18 ledger) 6912 2304 = true :=
  (pair (a:=6912) (b:=9088) (n:=2176) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=8960) (n:=2048) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=8832) (n:=1920) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=8704) (n:=1792) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=8576) (n:=1664) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=8448) (n:=1536) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=8320) (n:=1408) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=8192) (n:=1280) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=8064) (n:=1152) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=7936) (n:=1024) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=7808) (n:=896) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=7680) (n:=768) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=7552) (n:=640) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=7424) (n:=512) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=7296) (n:=384) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=7168) (n:=256) (m:=128) (f:=fineCheck widths 18 ledger) rfl (pair (a:=6912) (b:=7040) (n:=128) (m:=128) (f:=fineCheck widths 18 ledger) rfl fineProof6912At6912 fineProof6912At7040) fineProof6912At7168) fineProof6912At7296) fineProof6912At7424) fineProof6912At7552) fineProof6912At7680) fineProof6912At7808) fineProof6912At7936) fineProof6912At8064) fineProof6912At8192) fineProof6912At8320) fineProof6912At8448) fineProof6912At8576) fineProof6912At8704) fineProof6912At8832) fineProof6912At8960) fineProof6912At9088)

#print axioms fineProof6912
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
