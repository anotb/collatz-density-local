module
public import D37LadderLimits
public import D37SummitFine0
public import D37SummitFine2304
public import D37SummitFine4608
public import D37SummitFine6912
public import D37SummitFine9216
public import D37SummitFine11520
public import D37SummitFine13824
public import D37SummitFine16128
public import D37SummitFine18432

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Ladder (pair widths shares terminal fineCheck initial Ready)

theorem large : Lite.pack (fineCheck widths 18 ledger) 0 19010 = true :=
  (pair (a:=0) (b:=18432) (n:=18432) (m:=578) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=16128) (n:=16128) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=13824) (n:=13824) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=11520) (n:=11520) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=9216) (n:=9216) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=6912) (n:=6912) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=4608) (n:=4608) (m:=2304) (f:=fineCheck widths 18 ledger) rfl (pair (a:=0) (b:=2304) (n:=2304) (m:=2304) (f:=fineCheck widths 18 ledger) rfl fineProof0 fineProof2304) fineProof4608) fineProof6912) fineProof9216) fineProof11520) fineProof13824) fineProof16128) fineProof18432)

theorem ready : Ready widths shares 18 ledger peak :=
  ⟨terminal,first,all_coarse,large⟩

#print axioms large
#print axioms ready
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
