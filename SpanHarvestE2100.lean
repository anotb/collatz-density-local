module
public import SpanHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E2100CoreAt3715 : Lite.pack row 3715 8 = true := by decide +kernel
theorem E2100CoreAt3723 : Lite.pack row 3723 8 = true := by decide +kernel
theorem E2100CoreAt3731 : Lite.pack row 3731 8 = true := by decide +kernel
theorem E2100CoreAt3739 : Lite.pack row 3739 8 = true := by decide +kernel
theorem E2100CoreAt3747 : Lite.pack row 3747 8 = true := by decide +kernel
theorem E2100CoreAt3755 : Lite.pack row 3755 8 = true := by decide +kernel
theorem E2100CoreAt3763 : Lite.pack row 3763 8 = true := by decide +kernel
theorem E2100CoreAt3771 : Lite.pack row 3771 8 = true := by decide +kernel
theorem E2100CoreAt3779 : Lite.pack row 3779 8 = true := by decide +kernel
theorem E2100CoreAt3787 : Lite.pack row 3787 8 = true := by decide +kernel
theorem E2100CoreAt3795 : Lite.pack row 3795 8 = true := by decide +kernel
theorem E2100CoreAt3803 : Lite.pack row 3803 8 = true := by decide +kernel
theorem E2100CoreAt3811 : Lite.pack row 3811 8 = true := by decide +kernel
theorem E2100CoreAt3819 : Lite.pack row 3819 8 = true := by decide +kernel
theorem E2100CoreAt3827 : Lite.pack row 3827 8 = true := by decide +kernel
theorem E2100CoreAt3835 : Lite.pack row 3835 8 = true := by decide +kernel
theorem E2100CoreAt3843 : Lite.pack row 3843 8 = true := by decide +kernel
theorem E2100CoreAt3851 : Lite.pack row 3851 8 = true := by decide +kernel
theorem E2100CoreAt3859 : Lite.pack row 3859 8 = true := by decide +kernel
theorem E2100CoreAt3867 : Lite.pack row 3867 8 = true := by decide +kernel
theorem E2100CoreAt3875 : Lite.pack row 3875 8 = true := by decide +kernel
theorem E2100CoreAt3883 : Lite.pack row 3883 8 = true := by decide +kernel
theorem E2100CoreAt3891 : Lite.pack row 3891 8 = true := by decide +kernel
theorem E2100CoreAt3899 : Lite.pack row 3899 8 = true := by decide +kernel
theorem E2100CoreAt3907 : Lite.pack row 3907 8 = true := by decide +kernel
theorem E2100CoreAt3915 : Lite.pack row 3915 8 = true := by decide +kernel
theorem E2100CoreAt3923 : Lite.pack row 3923 8 = true := by decide +kernel
theorem E2100CoreAt3931 : Lite.pack row 3931 8 = true := by decide +kernel
theorem E2100CoreAt3939 : Lite.pack row 3939 8 = true := by decide +kernel
theorem E2100CoreAt3947 : Lite.pack row 3947 8 = true := by decide +kernel
theorem E2100CoreAt3955 : Lite.pack row 3955 8 = true := by decide +kernel
theorem E2100CoreAt3963 : Lite.pack row 3963 8 = true := by decide +kernel
theorem E2100CoreAt3971 : Lite.pack row 3971 8 = true := by decide +kernel
theorem E2100CoreAt3979 : Lite.pack row 3979 8 = true := by decide +kernel
theorem E2100CoreAt3987 : Lite.pack row 3987 8 = true := by decide +kernel
theorem E2100CoreAt3995 : Lite.pack row 3995 8 = true := by decide +kernel
theorem E2100CoreAt4003 : Lite.pack row 4003 8 = true := by decide +kernel
theorem E2100CoreAt4011 : Lite.pack row 4011 8 = true := by decide +kernel
theorem E2100CoreAt4019 : Lite.pack row 4019 8 = true := by decide +kernel
theorem E2100CoreAt4027 : Lite.pack row 4027 8 = true := by decide +kernel
theorem E2100CoreAt4035 : Lite.pack row 4035 8 = true := by decide +kernel
theorem E2100CoreAt4043 : Lite.pack row 4043 8 = true := by decide +kernel
theorem E2100CoreAt4051 : Lite.pack row 4051 8 = true := by decide +kernel
theorem E2100CoreAt4059 : Lite.pack row 4059 8 = true := by decide +kernel
theorem E2100CoreAt4067 : Lite.pack row 4067 8 = true := by decide +kernel
theorem E2100CoreAt4075 : Lite.pack row 4075 8 = true := by decide +kernel
theorem E2100CoreAt4083 : Lite.pack row 4083 8 = true := by decide +kernel
theorem E2100CoreAt4091 : Lite.pack row 4091 8 = true := by decide +kernel
theorem E2100CoreAt4099 : Lite.pack row 4099 8 = true := by decide +kernel
theorem E2100CoreAt4107 : Lite.pack row 4107 8 = true := by decide +kernel
theorem E2100CoreAt4115 : Lite.pack row 4115 8 = true := by decide +kernel
theorem E2100CoreAt4123 : Lite.pack row 4123 8 = true := by decide +kernel
theorem E2100CoreAt4131 : Lite.pack row 4131 4 = true := by decide +kernel

theorem E2100Core : Lite.pack row 3715 420 = true :=
  (Ladder.pair (f:=row) (a:=3715) (b:=3923) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=3715) (b:=3819) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=3715) (b:=3763) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3715) (b:=3739) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3715) (b:=3723) (n:=8) (m:=16) rfl E2100CoreAt3715 (Ladder.pair (f:=row) (a:=3723) (b:=3731) (n:=8) (m:=8) rfl E2100CoreAt3723 E2100CoreAt3731)) (Ladder.pair (f:=row) (a:=3739) (b:=3747) (n:=8) (m:=16) rfl E2100CoreAt3739 (Ladder.pair (f:=row) (a:=3747) (b:=3755) (n:=8) (m:=8) rfl E2100CoreAt3747 E2100CoreAt3755))) (Ladder.pair (f:=row) (a:=3763) (b:=3787) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3763) (b:=3771) (n:=8) (m:=16) rfl E2100CoreAt3763 (Ladder.pair (f:=row) (a:=3771) (b:=3779) (n:=8) (m:=8) rfl E2100CoreAt3771 E2100CoreAt3779)) (Ladder.pair (f:=row) (a:=3787) (b:=3803) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3787) (b:=3795) (n:=8) (m:=8) rfl E2100CoreAt3787 E2100CoreAt3795) (Ladder.pair (f:=row) (a:=3803) (b:=3811) (n:=8) (m:=8) rfl E2100CoreAt3803 E2100CoreAt3811)))) (Ladder.pair (f:=row) (a:=3819) (b:=3867) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3819) (b:=3843) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3819) (b:=3827) (n:=8) (m:=16) rfl E2100CoreAt3819 (Ladder.pair (f:=row) (a:=3827) (b:=3835) (n:=8) (m:=8) rfl E2100CoreAt3827 E2100CoreAt3835)) (Ladder.pair (f:=row) (a:=3843) (b:=3851) (n:=8) (m:=16) rfl E2100CoreAt3843 (Ladder.pair (f:=row) (a:=3851) (b:=3859) (n:=8) (m:=8) rfl E2100CoreAt3851 E2100CoreAt3859))) (Ladder.pair (f:=row) (a:=3867) (b:=3891) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3867) (b:=3875) (n:=8) (m:=16) rfl E2100CoreAt3867 (Ladder.pair (f:=row) (a:=3875) (b:=3883) (n:=8) (m:=8) rfl E2100CoreAt3875 E2100CoreAt3883)) (Ladder.pair (f:=row) (a:=3891) (b:=3907) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3891) (b:=3899) (n:=8) (m:=8) rfl E2100CoreAt3891 E2100CoreAt3899) (Ladder.pair (f:=row) (a:=3907) (b:=3915) (n:=8) (m:=8) rfl E2100CoreAt3907 E2100CoreAt3915))))) (Ladder.pair (f:=row) (a:=3923) (b:=4027) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=3923) (b:=3971) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3923) (b:=3947) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3923) (b:=3931) (n:=8) (m:=16) rfl E2100CoreAt3923 (Ladder.pair (f:=row) (a:=3931) (b:=3939) (n:=8) (m:=8) rfl E2100CoreAt3931 E2100CoreAt3939)) (Ladder.pair (f:=row) (a:=3947) (b:=3955) (n:=8) (m:=16) rfl E2100CoreAt3947 (Ladder.pair (f:=row) (a:=3955) (b:=3963) (n:=8) (m:=8) rfl E2100CoreAt3955 E2100CoreAt3963))) (Ladder.pair (f:=row) (a:=3971) (b:=3995) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3971) (b:=3979) (n:=8) (m:=16) rfl E2100CoreAt3971 (Ladder.pair (f:=row) (a:=3979) (b:=3987) (n:=8) (m:=8) rfl E2100CoreAt3979 E2100CoreAt3987)) (Ladder.pair (f:=row) (a:=3995) (b:=4011) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3995) (b:=4003) (n:=8) (m:=8) rfl E2100CoreAt3995 E2100CoreAt4003) (Ladder.pair (f:=row) (a:=4011) (b:=4019) (n:=8) (m:=8) rfl E2100CoreAt4011 E2100CoreAt4019)))) (Ladder.pair (f:=row) (a:=4027) (b:=4083) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=4027) (b:=4051) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=4027) (b:=4035) (n:=8) (m:=16) rfl E2100CoreAt4027 (Ladder.pair (f:=row) (a:=4035) (b:=4043) (n:=8) (m:=8) rfl E2100CoreAt4035 E2100CoreAt4043)) (Ladder.pair (f:=row) (a:=4051) (b:=4067) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=4051) (b:=4059) (n:=8) (m:=8) rfl E2100CoreAt4051 E2100CoreAt4059) (Ladder.pair (f:=row) (a:=4067) (b:=4075) (n:=8) (m:=8) rfl E2100CoreAt4067 E2100CoreAt4075))) (Ladder.pair (f:=row) (a:=4083) (b:=4107) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=4083) (b:=4091) (n:=8) (m:=16) rfl E2100CoreAt4083 (Ladder.pair (f:=row) (a:=4091) (b:=4099) (n:=8) (m:=8) rfl E2100CoreAt4091 E2100CoreAt4099)) (Ladder.pair (f:=row) (a:=4107) (b:=4123) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=4107) (b:=4115) (n:=8) (m:=8) rfl E2100CoreAt4107 E2100CoreAt4115) (Ladder.pair (f:=row) (a:=4123) (b:=4131) (n:=8) (m:=4) rfl E2100CoreAt4123 E2100CoreAt4131))))))

#print axioms E2100Core
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
