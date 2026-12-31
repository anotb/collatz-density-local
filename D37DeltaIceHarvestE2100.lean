module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E2100CoreAt3701 : Lite.pack row 3701 8 = true := by decide +kernel
theorem E2100CoreAt3709 : Lite.pack row 3709 8 = true := by decide +kernel
theorem E2100CoreAt3717 : Lite.pack row 3717 8 = true := by decide +kernel
theorem E2100CoreAt3725 : Lite.pack row 3725 8 = true := by decide +kernel
theorem E2100CoreAt3733 : Lite.pack row 3733 8 = true := by decide +kernel
theorem E2100CoreAt3741 : Lite.pack row 3741 8 = true := by decide +kernel
theorem E2100CoreAt3749 : Lite.pack row 3749 8 = true := by decide +kernel
theorem E2100CoreAt3757 : Lite.pack row 3757 8 = true := by decide +kernel
theorem E2100CoreAt3765 : Lite.pack row 3765 8 = true := by decide +kernel
theorem E2100CoreAt3773 : Lite.pack row 3773 8 = true := by decide +kernel
theorem E2100CoreAt3781 : Lite.pack row 3781 8 = true := by decide +kernel
theorem E2100CoreAt3789 : Lite.pack row 3789 8 = true := by decide +kernel
theorem E2100CoreAt3797 : Lite.pack row 3797 8 = true := by decide +kernel
theorem E2100CoreAt3805 : Lite.pack row 3805 8 = true := by decide +kernel
theorem E2100CoreAt3813 : Lite.pack row 3813 8 = true := by decide +kernel
theorem E2100CoreAt3821 : Lite.pack row 3821 8 = true := by decide +kernel
theorem E2100CoreAt3829 : Lite.pack row 3829 8 = true := by decide +kernel
theorem E2100CoreAt3837 : Lite.pack row 3837 8 = true := by decide +kernel
theorem E2100CoreAt3845 : Lite.pack row 3845 8 = true := by decide +kernel
theorem E2100CoreAt3853 : Lite.pack row 3853 8 = true := by decide +kernel
theorem E2100CoreAt3861 : Lite.pack row 3861 8 = true := by decide +kernel
theorem E2100CoreAt3869 : Lite.pack row 3869 8 = true := by decide +kernel
theorem E2100CoreAt3877 : Lite.pack row 3877 8 = true := by decide +kernel
theorem E2100CoreAt3885 : Lite.pack row 3885 8 = true := by decide +kernel
theorem E2100CoreAt3893 : Lite.pack row 3893 8 = true := by decide +kernel
theorem E2100CoreAt3901 : Lite.pack row 3901 8 = true := by decide +kernel
theorem E2100CoreAt3909 : Lite.pack row 3909 8 = true := by decide +kernel
theorem E2100CoreAt3917 : Lite.pack row 3917 8 = true := by decide +kernel
theorem E2100CoreAt3925 : Lite.pack row 3925 8 = true := by decide +kernel
theorem E2100CoreAt3933 : Lite.pack row 3933 8 = true := by decide +kernel
theorem E2100CoreAt3941 : Lite.pack row 3941 8 = true := by decide +kernel
theorem E2100CoreAt3949 : Lite.pack row 3949 8 = true := by decide +kernel
theorem E2100CoreAt3957 : Lite.pack row 3957 8 = true := by decide +kernel
theorem E2100CoreAt3965 : Lite.pack row 3965 8 = true := by decide +kernel
theorem E2100CoreAt3973 : Lite.pack row 3973 8 = true := by decide +kernel
theorem E2100CoreAt3981 : Lite.pack row 3981 8 = true := by decide +kernel
theorem E2100CoreAt3989 : Lite.pack row 3989 8 = true := by decide +kernel
theorem E2100CoreAt3997 : Lite.pack row 3997 8 = true := by decide +kernel
theorem E2100CoreAt4005 : Lite.pack row 4005 8 = true := by decide +kernel
theorem E2100CoreAt4013 : Lite.pack row 4013 8 = true := by decide +kernel
theorem E2100CoreAt4021 : Lite.pack row 4021 8 = true := by decide +kernel
theorem E2100CoreAt4029 : Lite.pack row 4029 8 = true := by decide +kernel
theorem E2100CoreAt4037 : Lite.pack row 4037 8 = true := by decide +kernel
theorem E2100CoreAt4045 : Lite.pack row 4045 8 = true := by decide +kernel
theorem E2100CoreAt4053 : Lite.pack row 4053 8 = true := by decide +kernel
theorem E2100CoreAt4061 : Lite.pack row 4061 8 = true := by decide +kernel
theorem E2100CoreAt4069 : Lite.pack row 4069 8 = true := by decide +kernel
theorem E2100CoreAt4077 : Lite.pack row 4077 8 = true := by decide +kernel
theorem E2100CoreAt4085 : Lite.pack row 4085 8 = true := by decide +kernel
theorem E2100CoreAt4093 : Lite.pack row 4093 8 = true := by decide +kernel
theorem E2100CoreAt4101 : Lite.pack row 4101 8 = true := by decide +kernel
theorem E2100CoreAt4109 : Lite.pack row 4109 8 = true := by decide +kernel
theorem E2100CoreAt4117 : Lite.pack row 4117 4 = true := by decide +kernel

theorem E2100Core : Lite.pack row 3701 420 = true :=
  (Ladder.pair (f:=row) (a:=3701) (b:=3909) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=3701) (b:=3805) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=3701) (b:=3749) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3701) (b:=3725) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3701) (b:=3709) (n:=8) (m:=16) rfl E2100CoreAt3701 (Ladder.pair (f:=row) (a:=3709) (b:=3717) (n:=8) (m:=8) rfl E2100CoreAt3709 E2100CoreAt3717)) (Ladder.pair (f:=row) (a:=3725) (b:=3733) (n:=8) (m:=16) rfl E2100CoreAt3725 (Ladder.pair (f:=row) (a:=3733) (b:=3741) (n:=8) (m:=8) rfl E2100CoreAt3733 E2100CoreAt3741))) (Ladder.pair (f:=row) (a:=3749) (b:=3773) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3749) (b:=3757) (n:=8) (m:=16) rfl E2100CoreAt3749 (Ladder.pair (f:=row) (a:=3757) (b:=3765) (n:=8) (m:=8) rfl E2100CoreAt3757 E2100CoreAt3765)) (Ladder.pair (f:=row) (a:=3773) (b:=3789) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3773) (b:=3781) (n:=8) (m:=8) rfl E2100CoreAt3773 E2100CoreAt3781) (Ladder.pair (f:=row) (a:=3789) (b:=3797) (n:=8) (m:=8) rfl E2100CoreAt3789 E2100CoreAt3797)))) (Ladder.pair (f:=row) (a:=3805) (b:=3853) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3805) (b:=3829) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3805) (b:=3813) (n:=8) (m:=16) rfl E2100CoreAt3805 (Ladder.pair (f:=row) (a:=3813) (b:=3821) (n:=8) (m:=8) rfl E2100CoreAt3813 E2100CoreAt3821)) (Ladder.pair (f:=row) (a:=3829) (b:=3837) (n:=8) (m:=16) rfl E2100CoreAt3829 (Ladder.pair (f:=row) (a:=3837) (b:=3845) (n:=8) (m:=8) rfl E2100CoreAt3837 E2100CoreAt3845))) (Ladder.pair (f:=row) (a:=3853) (b:=3877) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3853) (b:=3861) (n:=8) (m:=16) rfl E2100CoreAt3853 (Ladder.pair (f:=row) (a:=3861) (b:=3869) (n:=8) (m:=8) rfl E2100CoreAt3861 E2100CoreAt3869)) (Ladder.pair (f:=row) (a:=3877) (b:=3893) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3877) (b:=3885) (n:=8) (m:=8) rfl E2100CoreAt3877 E2100CoreAt3885) (Ladder.pair (f:=row) (a:=3893) (b:=3901) (n:=8) (m:=8) rfl E2100CoreAt3893 E2100CoreAt3901))))) (Ladder.pair (f:=row) (a:=3909) (b:=4013) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=3909) (b:=3957) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3909) (b:=3933) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3909) (b:=3917) (n:=8) (m:=16) rfl E2100CoreAt3909 (Ladder.pair (f:=row) (a:=3917) (b:=3925) (n:=8) (m:=8) rfl E2100CoreAt3917 E2100CoreAt3925)) (Ladder.pair (f:=row) (a:=3933) (b:=3941) (n:=8) (m:=16) rfl E2100CoreAt3933 (Ladder.pair (f:=row) (a:=3941) (b:=3949) (n:=8) (m:=8) rfl E2100CoreAt3941 E2100CoreAt3949))) (Ladder.pair (f:=row) (a:=3957) (b:=3981) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3957) (b:=3965) (n:=8) (m:=16) rfl E2100CoreAt3957 (Ladder.pair (f:=row) (a:=3965) (b:=3973) (n:=8) (m:=8) rfl E2100CoreAt3965 E2100CoreAt3973)) (Ladder.pair (f:=row) (a:=3981) (b:=3997) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3981) (b:=3989) (n:=8) (m:=8) rfl E2100CoreAt3981 E2100CoreAt3989) (Ladder.pair (f:=row) (a:=3997) (b:=4005) (n:=8) (m:=8) rfl E2100CoreAt3997 E2100CoreAt4005)))) (Ladder.pair (f:=row) (a:=4013) (b:=4069) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=4013) (b:=4037) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=4013) (b:=4021) (n:=8) (m:=16) rfl E2100CoreAt4013 (Ladder.pair (f:=row) (a:=4021) (b:=4029) (n:=8) (m:=8) rfl E2100CoreAt4021 E2100CoreAt4029)) (Ladder.pair (f:=row) (a:=4037) (b:=4053) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=4037) (b:=4045) (n:=8) (m:=8) rfl E2100CoreAt4037 E2100CoreAt4045) (Ladder.pair (f:=row) (a:=4053) (b:=4061) (n:=8) (m:=8) rfl E2100CoreAt4053 E2100CoreAt4061))) (Ladder.pair (f:=row) (a:=4069) (b:=4093) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=4069) (b:=4077) (n:=8) (m:=16) rfl E2100CoreAt4069 (Ladder.pair (f:=row) (a:=4077) (b:=4085) (n:=8) (m:=8) rfl E2100CoreAt4077 E2100CoreAt4085)) (Ladder.pair (f:=row) (a:=4093) (b:=4109) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=4093) (b:=4101) (n:=8) (m:=8) rfl E2100CoreAt4093 E2100CoreAt4101) (Ladder.pair (f:=row) (a:=4109) (b:=4117) (n:=8) (m:=4) rfl E2100CoreAt4109 E2100CoreAt4117))))))

#print axioms E2100Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
