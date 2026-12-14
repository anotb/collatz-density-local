module

public import Level.Count.Lift.LiftReplay
public import Level.Count.Lift.LiftOptimizedLedger

/-! Fixed arithmetic checks for 12664 requested budget entries. -/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay.Optimized

local notation "localChart" =>
  chart398

-- Each closed test reduces the selected arithmetic for up to 4095 entries.
set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc006 : checkLine localChart 600 6
    0 0 0 claimsc006 movesc006 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc007 : checkLine localChart 600 7
    claimsc006 0 0 claimsc007 movesc007 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc008 : checkLine localChart 600 8
    claimsc007 claimsc006 0 claimsc008 movesc008 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc009 : checkLine localChart 600 9
    claimsc008 claimsc007 0 claimsc009 movesc009 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc010 : checkLine localChart 600 10
    claimsc009 claimsc008 0 claimsc010 movesc010 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc011 : checkLine localChart 600 11
    claimsc010 claimsc009 0 claimsc011 movesc011 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc012 : checkLine localChart 600 12
    claimsc011 claimsc010 0 claimsc012 movesc012 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc013 : checkLine localChart 600 13
    claimsc012 claimsc011 0 claimsc013 movesc013 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc014 : checkLine localChart 600 14
    claimsc013 claimsc012 0 claimsc014 movesc014 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc015 : checkLine localChart 600 15
    claimsc014 claimsc013 0 claimsc015 movesc015 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc016 : checkLine localChart 600 16
    claimsc015 claimsc014 0 claimsc016 movesc016 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc017 : checkLine localChart 600 17
    claimsc016 claimsc015 0 claimsc017 movesc017 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc018 : checkLine localChart 600 18
    claimsc017 claimsc016 0 claimsc018 movesc018 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc019 : checkLine localChart 600 19
    claimsc018 claimsc017 0 claimsc019 movesc019 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc020 : checkLine localChart 600 20
    claimsc019 claimsc018 0 claimsc020 movesc020 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc021 : checkLine localChart 600 21
    claimsc020 claimsc019 0 claimsc021 movesc021 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc022 : checkLine localChart 600 22
    claimsc021 claimsc020 0 claimsc022 movesc022 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc023 : checkLine localChart 600 23
    claimsc022 claimsc021 0 claimsc023 movesc023 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc024 : checkLine localChart 600 24
    claimsc023 claimsc022 0 claimsc024 movesc024 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc025 : checkLine localChart 600 25
    claimsc024 claimsc023 0 claimsc025 movesc025 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc026 : checkLine localChart 600 26
    claimsc025 claimsc024 0 claimsc026 movesc026 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc027 : checkLine localChart 600 27
    claimsc026 claimsc025 0 claimsc027 movesc027 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc028 : checkLine localChart 600 28
    claimsc027 claimsc026 0 claimsc028 movesc028 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc029 : checkLine localChart 600 29
    claimsc028 claimsc027 0 claimsc029 movesc029 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc030 : checkLine localChart 600 30
    claimsc029 claimsc028 0 claimsc030 movesc030 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc031 : checkLine localChart 600 31
    claimsc030 claimsc029 0 claimsc031 movesc031 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc032 : checkLine localChart 600 32
    claimsc031 claimsc030 0 claimsc032 movesc032 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc033 : checkLine localChart 600 33
    claimsc032 claimsc031 0 claimsc033 movesc033 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc034 : checkLine localChart 600 34
    claimsc033 claimsc032 0 claimsc034 movesc034 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc035 : checkLine localChart 600 35
    claimsc034 claimsc033 0 claimsc035 movesc035 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc036 : checkLine localChart 600 36
    claimsc035 claimsc034 0 claimsc036 movesc036 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc037 : checkLine localChart 600 37
    claimsc036 claimsc035 0 claimsc037 movesc037 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc038 : checkLine localChart 600 38
    claimsc037 claimsc036 0 claimsc038 movesc038 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc039 : checkLine localChart 600 39
    claimsc038 claimsc037 0 claimsc039 movesc039 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc040 : checkLine localChart 600 40
    claimsc039 claimsc038 0 claimsc040 movesc040 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc041 : checkLine localChart 600 41
    claimsc040 claimsc039 0 claimsc041 movesc041 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc042 : checkLine localChart 600 42
    claimsc041 claimsc040 0 claimsc042 movesc042 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc043 : checkLine localChart 600 43
    claimsc042 claimsc041 0 claimsc043 movesc043 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc044 : checkLine localChart 600 44
    claimsc043 claimsc042 0 claimsc044 movesc044 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc045 : checkLine localChart 600 45
    claimsc044 claimsc043 0 claimsc045 movesc045 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc046 : checkLine localChart 600 46
    claimsc045 claimsc044 0 claimsc046 movesc046 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc047 : checkLine localChart 600 47
    claimsc046 claimsc045 0 claimsc047 movesc047 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc048 : checkLine localChart 600 48
    claimsc047 claimsc046 0 claimsc048 movesc048 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc049 : checkLine localChart 600 49
    claimsc048 claimsc047 0 claimsc049 movesc049 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc050 : checkLine localChart 600 50
    claimsc049 claimsc048 0 claimsc050 movesc050 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc051 : checkLine localChart 600 51
    claimsc050 claimsc049 0 claimsc051 movesc051 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc052 : checkLine localChart 600 52
    claimsc051 claimsc050 0 claimsc052 movesc052 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc053 : checkLine localChart 600 53
    claimsc052 claimsc051 0 claimsc053 movesc053 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc054 : checkLine localChart 600 54
    claimsc053 claimsc052 0 claimsc054 movesc054 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc055 : checkLine localChart 600 55
    claimsc054 claimsc053 0 claimsc055 movesc055 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc056 : checkLine localChart 600 56
    claimsc055 claimsc054 0 claimsc056 movesc056 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc057 : checkLine localChart 600 57
    claimsc056 claimsc055 0 claimsc057 movesc057 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc058 : checkLine localChart 600 58
    claimsc057 claimsc056 0 claimsc058 movesc058 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc059 : checkLine localChart 600 59
    claimsc058 claimsc057 0 claimsc059 movesc059 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc060 : checkLine localChart 600 60
    claimsc059 claimsc058 0 claimsc060 movesc060 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc061 : checkLine localChart 600 61
    claimsc060 claimsc059 0 claimsc061 movesc061 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc062 : checkLine localChart 600 62
    claimsc061 claimsc060 0 claimsc062 movesc062 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc063 : checkLine localChart 600 63
    claimsc062 claimsc061 0 claimsc063 movesc063 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc064 : checkLine localChart 600 64
    claimsc063 claimsc062 0 claimsc064 movesc064 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedc065 : checkLine localChart 600 65
    claimsc064 claimsc063 0 claimsc065 movesc065 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf088 : checkLine localChart 2400 88
    claimsf087 claimsf086 0 claimsf088 movesf088 = true := by
  decide +kernel

end CollatzLocal.Narrow.LiftReplay.Optimized
end
