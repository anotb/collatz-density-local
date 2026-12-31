module
public import D37DeltaBloomSet10Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q10Page4200At5723 : Lite.pack q10.test 5723 18 = true := by decide +kernel
theorem q10Page4200At5741 : Lite.pack q10.test 5741 18 = true := by decide +kernel
theorem q10Page4200At5759 : Lite.pack q10.test 5759 18 = true := by decide +kernel
theorem q10Page4200At5777 : Lite.pack q10.test 5777 18 = true := by decide +kernel
theorem q10Page4200At5795 : Lite.pack q10.test 5795 18 = true := by decide +kernel
theorem q10Page4200At5813 : Lite.pack q10.test 5813 18 = true := by decide +kernel
theorem q10Page4200At5831 : Lite.pack q10.test 5831 18 = true := by decide +kernel
theorem q10Page4200At5849 : Lite.pack q10.test 5849 18 = true := by decide +kernel
theorem q10Page4200At5867 : Lite.pack q10.test 5867 18 = true := by decide +kernel
theorem q10Page4200At5885 : Lite.pack q10.test 5885 18 = true := by decide +kernel
theorem q10Page4200At5903 : Lite.pack q10.test 5903 18 = true := by decide +kernel
theorem q10Page4200At5921 : Lite.pack q10.test 5921 18 = true := by decide +kernel
theorem q10Page4200At5939 : Lite.pack q10.test 5939 18 = true := by decide +kernel
theorem q10Page4200At5957 : Lite.pack q10.test 5957 18 = true := by decide +kernel
theorem q10Page4200At5975 : Lite.pack q10.test 5975 18 = true := by decide +kernel
theorem q10Page4200At5993 : Lite.pack q10.test 5993 18 = true := by decide +kernel
theorem q10Page4200At6011 : Lite.pack q10.test 6011 18 = true := by decide +kernel
theorem q10Page4200At6029 : Lite.pack q10.test 6029 18 = true := by decide +kernel
theorem q10Page4200At6047 : Lite.pack q10.test 6047 18 = true := by decide +kernel
theorem q10Page4200At6065 : Lite.pack q10.test 6065 18 = true := by decide +kernel
theorem q10Page4200At6083 : Lite.pack q10.test 6083 18 = true := by decide +kernel
theorem q10Page4200At6101 : Lite.pack q10.test 6101 18 = true := by decide +kernel
theorem q10Page4200At6119 : Lite.pack q10.test 6119 18 = true := by decide +kernel
theorem q10Page4200At6137 : Lite.pack q10.test 6137 18 = true := by decide +kernel
theorem q10Page4200At6155 : Lite.pack q10.test 6155 18 = true := by decide +kernel
theorem q10Page4200At6173 : Lite.pack q10.test 6173 18 = true := by decide +kernel
theorem q10Page4200At6191 : Lite.pack q10.test 6191 18 = true := by decide +kernel
theorem q10Page4200At6209 : Lite.pack q10.test 6209 18 = true := by decide +kernel
theorem q10Page4200At6227 : Lite.pack q10.test 6227 18 = true := by decide +kernel
theorem q10Page4200At6245 : Lite.pack q10.test 6245 18 = true := by decide +kernel
theorem q10Page4200At6263 : Lite.pack q10.test 6263 18 = true := by decide +kernel
theorem q10Page4200At6281 : Lite.pack q10.test 6281 18 = true := by decide +kernel
theorem q10Page4200At6299 : Lite.pack q10.test 6299 18 = true := by decide +kernel
theorem q10Page4200At6317 : Lite.pack q10.test 6317 18 = true := by decide +kernel
theorem q10Page4200At6335 : Lite.pack q10.test 6335 18 = true := by decide +kernel
theorem q10Page4200At6353 : Lite.pack q10.test 6353 18 = true := by decide +kernel
theorem q10Page4200At6371 : Lite.pack q10.test 6371 18 = true := by decide +kernel
theorem q10Page4200At6389 : Lite.pack q10.test 6389 18 = true := by decide +kernel
theorem q10Page4200At6407 : Lite.pack q10.test 6407 18 = true := by decide +kernel
theorem q10Page4200At6425 : Lite.pack q10.test 6425 18 = true := by decide +kernel
theorem q10Page4200At6443 : Lite.pack q10.test 6443 18 = true := by decide +kernel
theorem q10Page4200At6461 : Lite.pack q10.test 6461 18 = true := by decide +kernel
theorem q10Page4200At6479 : Lite.pack q10.test 6479 18 = true := by decide +kernel
theorem q10Page4200At6497 : Lite.pack q10.test 6497 18 = true := by decide +kernel
theorem q10Page4200At6515 : Lite.pack q10.test 6515 18 = true := by decide +kernel
theorem q10Page4200At6533 : Lite.pack q10.test 6533 18 = true := by decide +kernel
theorem q10Page4200At6551 : Lite.pack q10.test 6551 12 = true := by decide +kernel

theorem q10Page4200 : Lite.pack q10.test 5723 840 = true :=
  (Ladder.pair (f:=q10.test) (a:=5723) (b:=6299) (n:=576) (m:=264) rfl (Ladder.pair (f:=q10.test) (a:=5723) (b:=6011) (n:=288) (m:=288) rfl (Ladder.pair (f:=q10.test) (a:=5723) (b:=5867) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=5723) (b:=5795) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=5723) (b:=5759) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5723) (b:=5741) (n:=18) (m:=18) rfl q10Page4200At5723 q10Page4200At5741) (Ladder.pair (f:=q10.test) (a:=5759) (b:=5777) (n:=18) (m:=18) rfl q10Page4200At5759 q10Page4200At5777)) (Ladder.pair (f:=q10.test) (a:=5795) (b:=5831) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5795) (b:=5813) (n:=18) (m:=18) rfl q10Page4200At5795 q10Page4200At5813) (Ladder.pair (f:=q10.test) (a:=5831) (b:=5849) (n:=18) (m:=18) rfl q10Page4200At5831 q10Page4200At5849))) (Ladder.pair (f:=q10.test) (a:=5867) (b:=5939) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=5867) (b:=5903) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5867) (b:=5885) (n:=18) (m:=18) rfl q10Page4200At5867 q10Page4200At5885) (Ladder.pair (f:=q10.test) (a:=5903) (b:=5921) (n:=18) (m:=18) rfl q10Page4200At5903 q10Page4200At5921)) (Ladder.pair (f:=q10.test) (a:=5939) (b:=5975) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5939) (b:=5957) (n:=18) (m:=18) rfl q10Page4200At5939 q10Page4200At5957) (Ladder.pair (f:=q10.test) (a:=5975) (b:=5993) (n:=18) (m:=18) rfl q10Page4200At5975 q10Page4200At5993)))) (Ladder.pair (f:=q10.test) (a:=6011) (b:=6155) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=6011) (b:=6083) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=6011) (b:=6047) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6011) (b:=6029) (n:=18) (m:=18) rfl q10Page4200At6011 q10Page4200At6029) (Ladder.pair (f:=q10.test) (a:=6047) (b:=6065) (n:=18) (m:=18) rfl q10Page4200At6047 q10Page4200At6065)) (Ladder.pair (f:=q10.test) (a:=6083) (b:=6119) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6083) (b:=6101) (n:=18) (m:=18) rfl q10Page4200At6083 q10Page4200At6101) (Ladder.pair (f:=q10.test) (a:=6119) (b:=6137) (n:=18) (m:=18) rfl q10Page4200At6119 q10Page4200At6137))) (Ladder.pair (f:=q10.test) (a:=6155) (b:=6227) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=6155) (b:=6191) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6155) (b:=6173) (n:=18) (m:=18) rfl q10Page4200At6155 q10Page4200At6173) (Ladder.pair (f:=q10.test) (a:=6191) (b:=6209) (n:=18) (m:=18) rfl q10Page4200At6191 q10Page4200At6209)) (Ladder.pair (f:=q10.test) (a:=6227) (b:=6263) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6227) (b:=6245) (n:=18) (m:=18) rfl q10Page4200At6227 q10Page4200At6245) (Ladder.pair (f:=q10.test) (a:=6263) (b:=6281) (n:=18) (m:=18) rfl q10Page4200At6263 q10Page4200At6281))))) (Ladder.pair (f:=q10.test) (a:=6299) (b:=6443) (n:=144) (m:=120) rfl (Ladder.pair (f:=q10.test) (a:=6299) (b:=6371) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=6299) (b:=6335) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6299) (b:=6317) (n:=18) (m:=18) rfl q10Page4200At6299 q10Page4200At6317) (Ladder.pair (f:=q10.test) (a:=6335) (b:=6353) (n:=18) (m:=18) rfl q10Page4200At6335 q10Page4200At6353)) (Ladder.pair (f:=q10.test) (a:=6371) (b:=6407) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6371) (b:=6389) (n:=18) (m:=18) rfl q10Page4200At6371 q10Page4200At6389) (Ladder.pair (f:=q10.test) (a:=6407) (b:=6425) (n:=18) (m:=18) rfl q10Page4200At6407 q10Page4200At6425))) (Ladder.pair (f:=q10.test) (a:=6443) (b:=6515) (n:=72) (m:=48) rfl (Ladder.pair (f:=q10.test) (a:=6443) (b:=6479) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6443) (b:=6461) (n:=18) (m:=18) rfl q10Page4200At6443 q10Page4200At6461) (Ladder.pair (f:=q10.test) (a:=6479) (b:=6497) (n:=18) (m:=18) rfl q10Page4200At6479 q10Page4200At6497)) (Ladder.pair (f:=q10.test) (a:=6515) (b:=6551) (n:=36) (m:=12) rfl (Ladder.pair (f:=q10.test) (a:=6515) (b:=6533) (n:=18) (m:=18) rfl q10Page4200At6515 q10Page4200At6533) q10Page4200At6551))))

#print axioms q10Page4200

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
