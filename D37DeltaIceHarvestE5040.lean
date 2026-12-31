module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E5040CoreAt6641 : Lite.pack row 6641 8 = true := by decide +kernel
theorem E5040CoreAt6649 : Lite.pack row 6649 8 = true := by decide +kernel
theorem E5040CoreAt6657 : Lite.pack row 6657 8 = true := by decide +kernel
theorem E5040CoreAt6665 : Lite.pack row 6665 8 = true := by decide +kernel
theorem E5040CoreAt6673 : Lite.pack row 6673 8 = true := by decide +kernel
theorem E5040CoreAt6681 : Lite.pack row 6681 8 = true := by decide +kernel
theorem E5040CoreAt6689 : Lite.pack row 6689 8 = true := by decide +kernel
theorem E5040CoreAt6697 : Lite.pack row 6697 8 = true := by decide +kernel
theorem E5040CoreAt6705 : Lite.pack row 6705 8 = true := by decide +kernel
theorem E5040CoreAt6713 : Lite.pack row 6713 8 = true := by decide +kernel
theorem E5040CoreAt6721 : Lite.pack row 6721 8 = true := by decide +kernel
theorem E5040CoreAt6729 : Lite.pack row 6729 8 = true := by decide +kernel
theorem E5040CoreAt6737 : Lite.pack row 6737 8 = true := by decide +kernel
theorem E5040CoreAt6745 : Lite.pack row 6745 8 = true := by decide +kernel
theorem E5040CoreAt6753 : Lite.pack row 6753 8 = true := by decide +kernel
theorem E5040CoreAt6761 : Lite.pack row 6761 8 = true := by decide +kernel
theorem E5040CoreAt6769 : Lite.pack row 6769 8 = true := by decide +kernel
theorem E5040CoreAt6777 : Lite.pack row 6777 8 = true := by decide +kernel
theorem E5040CoreAt6785 : Lite.pack row 6785 8 = true := by decide +kernel
theorem E5040CoreAt6793 : Lite.pack row 6793 8 = true := by decide +kernel
theorem E5040CoreAt6801 : Lite.pack row 6801 8 = true := by decide +kernel
theorem E5040CoreAt6809 : Lite.pack row 6809 8 = true := by decide +kernel
theorem E5040CoreAt6817 : Lite.pack row 6817 8 = true := by decide +kernel
theorem E5040CoreAt6825 : Lite.pack row 6825 8 = true := by decide +kernel
theorem E5040CoreAt6833 : Lite.pack row 6833 8 = true := by decide +kernel
theorem E5040CoreAt6841 : Lite.pack row 6841 8 = true := by decide +kernel
theorem E5040CoreAt6849 : Lite.pack row 6849 8 = true := by decide +kernel
theorem E5040CoreAt6857 : Lite.pack row 6857 8 = true := by decide +kernel
theorem E5040CoreAt6865 : Lite.pack row 6865 8 = true := by decide +kernel
theorem E5040CoreAt6873 : Lite.pack row 6873 8 = true := by decide +kernel
theorem E5040CoreAt6881 : Lite.pack row 6881 8 = true := by decide +kernel
theorem E5040CoreAt6889 : Lite.pack row 6889 8 = true := by decide +kernel
theorem E5040CoreAt6897 : Lite.pack row 6897 8 = true := by decide +kernel
theorem E5040CoreAt6905 : Lite.pack row 6905 8 = true := by decide +kernel
theorem E5040CoreAt6913 : Lite.pack row 6913 8 = true := by decide +kernel
theorem E5040CoreAt6921 : Lite.pack row 6921 8 = true := by decide +kernel
theorem E5040CoreAt6929 : Lite.pack row 6929 8 = true := by decide +kernel
theorem E5040CoreAt6937 : Lite.pack row 6937 8 = true := by decide +kernel
theorem E5040CoreAt6945 : Lite.pack row 6945 8 = true := by decide +kernel
theorem E5040CoreAt6953 : Lite.pack row 6953 8 = true := by decide +kernel
theorem E5040CoreAt6961 : Lite.pack row 6961 8 = true := by decide +kernel
theorem E5040CoreAt6969 : Lite.pack row 6969 8 = true := by decide +kernel
theorem E5040CoreAt6977 : Lite.pack row 6977 8 = true := by decide +kernel
theorem E5040CoreAt6985 : Lite.pack row 6985 8 = true := by decide +kernel
theorem E5040CoreAt6993 : Lite.pack row 6993 8 = true := by decide +kernel
theorem E5040CoreAt7001 : Lite.pack row 7001 8 = true := by decide +kernel
theorem E5040CoreAt7009 : Lite.pack row 7009 8 = true := by decide +kernel
theorem E5040CoreAt7017 : Lite.pack row 7017 8 = true := by decide +kernel
theorem E5040CoreAt7025 : Lite.pack row 7025 8 = true := by decide +kernel
theorem E5040CoreAt7033 : Lite.pack row 7033 8 = true := by decide +kernel
theorem E5040CoreAt7041 : Lite.pack row 7041 8 = true := by decide +kernel
theorem E5040CoreAt7049 : Lite.pack row 7049 8 = true := by decide +kernel
theorem E5040CoreAt7057 : Lite.pack row 7057 4 = true := by decide +kernel

theorem E5040Core : Lite.pack row 6641 420 = true :=
  (Ladder.pair (f:=row) (a:=6641) (b:=6849) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=6641) (b:=6745) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=6641) (b:=6689) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6641) (b:=6665) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6641) (b:=6649) (n:=8) (m:=16) rfl E5040CoreAt6641 (Ladder.pair (f:=row) (a:=6649) (b:=6657) (n:=8) (m:=8) rfl E5040CoreAt6649 E5040CoreAt6657)) (Ladder.pair (f:=row) (a:=6665) (b:=6673) (n:=8) (m:=16) rfl E5040CoreAt6665 (Ladder.pair (f:=row) (a:=6673) (b:=6681) (n:=8) (m:=8) rfl E5040CoreAt6673 E5040CoreAt6681))) (Ladder.pair (f:=row) (a:=6689) (b:=6713) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6689) (b:=6697) (n:=8) (m:=16) rfl E5040CoreAt6689 (Ladder.pair (f:=row) (a:=6697) (b:=6705) (n:=8) (m:=8) rfl E5040CoreAt6697 E5040CoreAt6705)) (Ladder.pair (f:=row) (a:=6713) (b:=6729) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6713) (b:=6721) (n:=8) (m:=8) rfl E5040CoreAt6713 E5040CoreAt6721) (Ladder.pair (f:=row) (a:=6729) (b:=6737) (n:=8) (m:=8) rfl E5040CoreAt6729 E5040CoreAt6737)))) (Ladder.pair (f:=row) (a:=6745) (b:=6793) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6745) (b:=6769) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6745) (b:=6753) (n:=8) (m:=16) rfl E5040CoreAt6745 (Ladder.pair (f:=row) (a:=6753) (b:=6761) (n:=8) (m:=8) rfl E5040CoreAt6753 E5040CoreAt6761)) (Ladder.pair (f:=row) (a:=6769) (b:=6777) (n:=8) (m:=16) rfl E5040CoreAt6769 (Ladder.pair (f:=row) (a:=6777) (b:=6785) (n:=8) (m:=8) rfl E5040CoreAt6777 E5040CoreAt6785))) (Ladder.pair (f:=row) (a:=6793) (b:=6817) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6793) (b:=6801) (n:=8) (m:=16) rfl E5040CoreAt6793 (Ladder.pair (f:=row) (a:=6801) (b:=6809) (n:=8) (m:=8) rfl E5040CoreAt6801 E5040CoreAt6809)) (Ladder.pair (f:=row) (a:=6817) (b:=6833) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6817) (b:=6825) (n:=8) (m:=8) rfl E5040CoreAt6817 E5040CoreAt6825) (Ladder.pair (f:=row) (a:=6833) (b:=6841) (n:=8) (m:=8) rfl E5040CoreAt6833 E5040CoreAt6841))))) (Ladder.pair (f:=row) (a:=6849) (b:=6953) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=6849) (b:=6897) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6849) (b:=6873) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6849) (b:=6857) (n:=8) (m:=16) rfl E5040CoreAt6849 (Ladder.pair (f:=row) (a:=6857) (b:=6865) (n:=8) (m:=8) rfl E5040CoreAt6857 E5040CoreAt6865)) (Ladder.pair (f:=row) (a:=6873) (b:=6881) (n:=8) (m:=16) rfl E5040CoreAt6873 (Ladder.pair (f:=row) (a:=6881) (b:=6889) (n:=8) (m:=8) rfl E5040CoreAt6881 E5040CoreAt6889))) (Ladder.pair (f:=row) (a:=6897) (b:=6921) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6897) (b:=6905) (n:=8) (m:=16) rfl E5040CoreAt6897 (Ladder.pair (f:=row) (a:=6905) (b:=6913) (n:=8) (m:=8) rfl E5040CoreAt6905 E5040CoreAt6913)) (Ladder.pair (f:=row) (a:=6921) (b:=6937) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6921) (b:=6929) (n:=8) (m:=8) rfl E5040CoreAt6921 E5040CoreAt6929) (Ladder.pair (f:=row) (a:=6937) (b:=6945) (n:=8) (m:=8) rfl E5040CoreAt6937 E5040CoreAt6945)))) (Ladder.pair (f:=row) (a:=6953) (b:=7009) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=6953) (b:=6977) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6953) (b:=6961) (n:=8) (m:=16) rfl E5040CoreAt6953 (Ladder.pair (f:=row) (a:=6961) (b:=6969) (n:=8) (m:=8) rfl E5040CoreAt6961 E5040CoreAt6969)) (Ladder.pair (f:=row) (a:=6977) (b:=6993) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6977) (b:=6985) (n:=8) (m:=8) rfl E5040CoreAt6977 E5040CoreAt6985) (Ladder.pair (f:=row) (a:=6993) (b:=7001) (n:=8) (m:=8) rfl E5040CoreAt6993 E5040CoreAt7001))) (Ladder.pair (f:=row) (a:=7009) (b:=7033) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=7009) (b:=7017) (n:=8) (m:=16) rfl E5040CoreAt7009 (Ladder.pair (f:=row) (a:=7017) (b:=7025) (n:=8) (m:=8) rfl E5040CoreAt7017 E5040CoreAt7025)) (Ladder.pair (f:=row) (a:=7033) (b:=7049) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=7033) (b:=7041) (n:=8) (m:=8) rfl E5040CoreAt7033 E5040CoreAt7041) (Ladder.pair (f:=row) (a:=7049) (b:=7057) (n:=8) (m:=4) rfl E5040CoreAt7049 E5040CoreAt7057))))))

#print axioms E5040Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
