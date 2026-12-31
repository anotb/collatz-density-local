module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E4200CoreAt5801 : Lite.pack row 5801 8 = true := by decide +kernel
theorem E4200CoreAt5809 : Lite.pack row 5809 8 = true := by decide +kernel
theorem E4200CoreAt5817 : Lite.pack row 5817 8 = true := by decide +kernel
theorem E4200CoreAt5825 : Lite.pack row 5825 8 = true := by decide +kernel
theorem E4200CoreAt5833 : Lite.pack row 5833 8 = true := by decide +kernel
theorem E4200CoreAt5841 : Lite.pack row 5841 8 = true := by decide +kernel
theorem E4200CoreAt5849 : Lite.pack row 5849 8 = true := by decide +kernel
theorem E4200CoreAt5857 : Lite.pack row 5857 8 = true := by decide +kernel
theorem E4200CoreAt5865 : Lite.pack row 5865 8 = true := by decide +kernel
theorem E4200CoreAt5873 : Lite.pack row 5873 8 = true := by decide +kernel
theorem E4200CoreAt5881 : Lite.pack row 5881 8 = true := by decide +kernel
theorem E4200CoreAt5889 : Lite.pack row 5889 8 = true := by decide +kernel
theorem E4200CoreAt5897 : Lite.pack row 5897 8 = true := by decide +kernel
theorem E4200CoreAt5905 : Lite.pack row 5905 8 = true := by decide +kernel
theorem E4200CoreAt5913 : Lite.pack row 5913 8 = true := by decide +kernel
theorem E4200CoreAt5921 : Lite.pack row 5921 8 = true := by decide +kernel
theorem E4200CoreAt5929 : Lite.pack row 5929 8 = true := by decide +kernel
theorem E4200CoreAt5937 : Lite.pack row 5937 8 = true := by decide +kernel
theorem E4200CoreAt5945 : Lite.pack row 5945 8 = true := by decide +kernel
theorem E4200CoreAt5953 : Lite.pack row 5953 8 = true := by decide +kernel
theorem E4200CoreAt5961 : Lite.pack row 5961 8 = true := by decide +kernel
theorem E4200CoreAt5969 : Lite.pack row 5969 8 = true := by decide +kernel
theorem E4200CoreAt5977 : Lite.pack row 5977 8 = true := by decide +kernel
theorem E4200CoreAt5985 : Lite.pack row 5985 8 = true := by decide +kernel
theorem E4200CoreAt5993 : Lite.pack row 5993 8 = true := by decide +kernel
theorem E4200CoreAt6001 : Lite.pack row 6001 8 = true := by decide +kernel
theorem E4200CoreAt6009 : Lite.pack row 6009 8 = true := by decide +kernel
theorem E4200CoreAt6017 : Lite.pack row 6017 8 = true := by decide +kernel
theorem E4200CoreAt6025 : Lite.pack row 6025 8 = true := by decide +kernel
theorem E4200CoreAt6033 : Lite.pack row 6033 8 = true := by decide +kernel
theorem E4200CoreAt6041 : Lite.pack row 6041 8 = true := by decide +kernel
theorem E4200CoreAt6049 : Lite.pack row 6049 8 = true := by decide +kernel
theorem E4200CoreAt6057 : Lite.pack row 6057 8 = true := by decide +kernel
theorem E4200CoreAt6065 : Lite.pack row 6065 8 = true := by decide +kernel
theorem E4200CoreAt6073 : Lite.pack row 6073 8 = true := by decide +kernel
theorem E4200CoreAt6081 : Lite.pack row 6081 8 = true := by decide +kernel
theorem E4200CoreAt6089 : Lite.pack row 6089 8 = true := by decide +kernel
theorem E4200CoreAt6097 : Lite.pack row 6097 8 = true := by decide +kernel
theorem E4200CoreAt6105 : Lite.pack row 6105 8 = true := by decide +kernel
theorem E4200CoreAt6113 : Lite.pack row 6113 8 = true := by decide +kernel
theorem E4200CoreAt6121 : Lite.pack row 6121 8 = true := by decide +kernel
theorem E4200CoreAt6129 : Lite.pack row 6129 8 = true := by decide +kernel
theorem E4200CoreAt6137 : Lite.pack row 6137 8 = true := by decide +kernel
theorem E4200CoreAt6145 : Lite.pack row 6145 8 = true := by decide +kernel
theorem E4200CoreAt6153 : Lite.pack row 6153 8 = true := by decide +kernel
theorem E4200CoreAt6161 : Lite.pack row 6161 8 = true := by decide +kernel
theorem E4200CoreAt6169 : Lite.pack row 6169 8 = true := by decide +kernel
theorem E4200CoreAt6177 : Lite.pack row 6177 8 = true := by decide +kernel
theorem E4200CoreAt6185 : Lite.pack row 6185 8 = true := by decide +kernel
theorem E4200CoreAt6193 : Lite.pack row 6193 8 = true := by decide +kernel
theorem E4200CoreAt6201 : Lite.pack row 6201 8 = true := by decide +kernel
theorem E4200CoreAt6209 : Lite.pack row 6209 8 = true := by decide +kernel
theorem E4200CoreAt6217 : Lite.pack row 6217 4 = true := by decide +kernel

theorem E4200Core : Lite.pack row 5801 420 = true :=
  (Ladder.pair (f:=row) (a:=5801) (b:=6009) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=5801) (b:=5905) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=5801) (b:=5849) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5801) (b:=5825) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5801) (b:=5809) (n:=8) (m:=16) rfl E4200CoreAt5801 (Ladder.pair (f:=row) (a:=5809) (b:=5817) (n:=8) (m:=8) rfl E4200CoreAt5809 E4200CoreAt5817)) (Ladder.pair (f:=row) (a:=5825) (b:=5833) (n:=8) (m:=16) rfl E4200CoreAt5825 (Ladder.pair (f:=row) (a:=5833) (b:=5841) (n:=8) (m:=8) rfl E4200CoreAt5833 E4200CoreAt5841))) (Ladder.pair (f:=row) (a:=5849) (b:=5873) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5849) (b:=5857) (n:=8) (m:=16) rfl E4200CoreAt5849 (Ladder.pair (f:=row) (a:=5857) (b:=5865) (n:=8) (m:=8) rfl E4200CoreAt5857 E4200CoreAt5865)) (Ladder.pair (f:=row) (a:=5873) (b:=5889) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5873) (b:=5881) (n:=8) (m:=8) rfl E4200CoreAt5873 E4200CoreAt5881) (Ladder.pair (f:=row) (a:=5889) (b:=5897) (n:=8) (m:=8) rfl E4200CoreAt5889 E4200CoreAt5897)))) (Ladder.pair (f:=row) (a:=5905) (b:=5953) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5905) (b:=5929) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5905) (b:=5913) (n:=8) (m:=16) rfl E4200CoreAt5905 (Ladder.pair (f:=row) (a:=5913) (b:=5921) (n:=8) (m:=8) rfl E4200CoreAt5913 E4200CoreAt5921)) (Ladder.pair (f:=row) (a:=5929) (b:=5937) (n:=8) (m:=16) rfl E4200CoreAt5929 (Ladder.pair (f:=row) (a:=5937) (b:=5945) (n:=8) (m:=8) rfl E4200CoreAt5937 E4200CoreAt5945))) (Ladder.pair (f:=row) (a:=5953) (b:=5977) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5953) (b:=5961) (n:=8) (m:=16) rfl E4200CoreAt5953 (Ladder.pair (f:=row) (a:=5961) (b:=5969) (n:=8) (m:=8) rfl E4200CoreAt5961 E4200CoreAt5969)) (Ladder.pair (f:=row) (a:=5977) (b:=5993) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5977) (b:=5985) (n:=8) (m:=8) rfl E4200CoreAt5977 E4200CoreAt5985) (Ladder.pair (f:=row) (a:=5993) (b:=6001) (n:=8) (m:=8) rfl E4200CoreAt5993 E4200CoreAt6001))))) (Ladder.pair (f:=row) (a:=6009) (b:=6113) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=6009) (b:=6057) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6009) (b:=6033) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6009) (b:=6017) (n:=8) (m:=16) rfl E4200CoreAt6009 (Ladder.pair (f:=row) (a:=6017) (b:=6025) (n:=8) (m:=8) rfl E4200CoreAt6017 E4200CoreAt6025)) (Ladder.pair (f:=row) (a:=6033) (b:=6041) (n:=8) (m:=16) rfl E4200CoreAt6033 (Ladder.pair (f:=row) (a:=6041) (b:=6049) (n:=8) (m:=8) rfl E4200CoreAt6041 E4200CoreAt6049))) (Ladder.pair (f:=row) (a:=6057) (b:=6081) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6057) (b:=6065) (n:=8) (m:=16) rfl E4200CoreAt6057 (Ladder.pair (f:=row) (a:=6065) (b:=6073) (n:=8) (m:=8) rfl E4200CoreAt6065 E4200CoreAt6073)) (Ladder.pair (f:=row) (a:=6081) (b:=6097) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6081) (b:=6089) (n:=8) (m:=8) rfl E4200CoreAt6081 E4200CoreAt6089) (Ladder.pair (f:=row) (a:=6097) (b:=6105) (n:=8) (m:=8) rfl E4200CoreAt6097 E4200CoreAt6105)))) (Ladder.pair (f:=row) (a:=6113) (b:=6169) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=6113) (b:=6137) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6113) (b:=6121) (n:=8) (m:=16) rfl E4200CoreAt6113 (Ladder.pair (f:=row) (a:=6121) (b:=6129) (n:=8) (m:=8) rfl E4200CoreAt6121 E4200CoreAt6129)) (Ladder.pair (f:=row) (a:=6137) (b:=6153) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6137) (b:=6145) (n:=8) (m:=8) rfl E4200CoreAt6137 E4200CoreAt6145) (Ladder.pair (f:=row) (a:=6153) (b:=6161) (n:=8) (m:=8) rfl E4200CoreAt6153 E4200CoreAt6161))) (Ladder.pair (f:=row) (a:=6169) (b:=6193) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=6169) (b:=6177) (n:=8) (m:=16) rfl E4200CoreAt6169 (Ladder.pair (f:=row) (a:=6177) (b:=6185) (n:=8) (m:=8) rfl E4200CoreAt6177 E4200CoreAt6185)) (Ladder.pair (f:=row) (a:=6193) (b:=6209) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=6193) (b:=6201) (n:=8) (m:=8) rfl E4200CoreAt6193 E4200CoreAt6201) (Ladder.pair (f:=row) (a:=6209) (b:=6217) (n:=8) (m:=4) rfl E4200CoreAt6209 E4200CoreAt6217))))))

#print axioms E4200Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
