module
public import D37LadderLimits
public import D37PaceFine0
public import D37PaceFine2304
public import D37PaceFine4608
public import D37PaceFine6912
public import D37PaceFine9216
public import D37PaceFine11520
public import D37PaceFine13824
public import D37PaceFine16128

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Slim
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)

theorem large : Lite.pack (fineCheck widths 18 ledger) 0 18331 = true :=
  (pair (a:=0) (b:=16128) (n:=16128) (m:=2203) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=13824) (n:=13824) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=11520) (n:=11520) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=9216) (n:=9216) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=6912) (n:=6912) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=4608) (n:=4608) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=2304) (n:=2304) (m:=2304) (f:=fineCheck widths 18 ledger) rfl fineProof0 fineProof2304) fineProof4608) fineProof6912) fineProof9216) fineProof11520) fineProof13824) fineProof16128)

theorem ready : Ready widths shares 18 ledger peak :=
  ⟨terminal,first,all_coarse,large⟩

#print axioms large
#print axioms ready
end CollatzLocal.Narrow.DensityRoute.Port.Slim
end
