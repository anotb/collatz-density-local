module

public import Level.Count.Lift.LiftReplay
public import Level.Count.Lift.LiftOptimizedLedger

/-! Fixed arithmetic checks for 68166 requested budget entries. -/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay.Optimized

local notation "localChart" =>
  chart398

-- Each closed test reduces the selected arithmetic for up to 4095 entries.
set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf040 : checkLine localChart 2400 40
    claimsf039 0 claimsc040 claimsf040 movesf040 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf042 : checkLine localChart 2400 42
    claimsf041 claimsf040 claimsc042 claimsf042 movesf042 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf044 : checkLine localChart 2400 44
    claimsf043 claimsf042 claimsc044 claimsf044 movesf044 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf046 : checkLine localChart 2400 46
    claimsf045 claimsf044 claimsc046 claimsf046 movesf046 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf048 : checkLine localChart 2400 48
    claimsf047 claimsf046 claimsc048 claimsf048 movesf048 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf050 : checkLine localChart 2400 50
    claimsf049 claimsf048 claimsc050 claimsf050 movesf050 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf052 : checkLine localChart 2400 52
    claimsf051 claimsf050 claimsc052 claimsf052 movesf052 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf054 : checkLine localChart 2400 54
    claimsf053 claimsf052 claimsc054 claimsf054 movesf054 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf056 : checkLine localChart 2400 56
    claimsf055 claimsf054 claimsc056 claimsf056 movesf056 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf058 : checkLine localChart 2400 58
    claimsf057 claimsf056 claimsc058 claimsf058 movesf058 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf060 : checkLine localChart 2400 60
    claimsf059 claimsf058 claimsc060 claimsf060 movesf060 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf062 : checkLine localChart 2400 62
    claimsf061 claimsf060 claimsc062 claimsf062 movesf062 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf064 : checkLine localChart 2400 64
    claimsf063 claimsf062 claimsc064 claimsf064 movesf064 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf066 : checkLine localChart 2400 66
    claimsf065 claimsf064 0 claimsf066 movesf066 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf068 : checkLine localChart 2400 68
    claimsf067 claimsf066 0 claimsf068 movesf068 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf070 : checkLine localChart 2400 70
    claimsf069 claimsf068 0 claimsf070 movesf070 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf072 : checkLine localChart 2400 72
    claimsf071 claimsf070 0 claimsf072 movesf072 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf074 : checkLine localChart 2400 74
    claimsf073 claimsf072 0 claimsf074 movesf074 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf076 : checkLine localChart 2400 76
    claimsf075 claimsf074 0 claimsf076 movesf076 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf078 : checkLine localChart 2400 78
    claimsf077 claimsf076 0 claimsf078 movesf078 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf080 : checkLine localChart 2400 80
    claimsf079 claimsf078 0 claimsf080 movesf080 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf082 : checkLine localChart 2400 82
    claimsf081 claimsf080 0 claimsf082 movesf082 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf084 : checkLine localChart 2400 84
    claimsf083 claimsf082 0 claimsf084 movesf084 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf086 : checkLine localChart 2400 86
    claimsf085 claimsf084 0 claimsf086 movesf086 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf089 : checkLine localChart 2400 89
    claimsf088 claimsf087 0 claimsf089 movesf089 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf091 : checkLine localChart 2400 91
    claimsf090 claimsf089 0 claimsf091 movesf091 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf093 : checkLine localChart 2400 93
    claimsf092 claimsf091 0 claimsf093 movesf093 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf095 : checkLine localChart 2400 95
    claimsf094 claimsf093 0 claimsf095 movesf095 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf097 : checkLine localChart 2400 97
    claimsf096 claimsf095 0 claimsf097 movesf097 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf099 : checkLine localChart 2400 99
    claimsf098 claimsf097 0 claimsf099 movesf099 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf100 : checkLine localChart 2400 100
    claimsf099 claimsf098 0 claimsf100 movesf100 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf103 : checkLine localChart 2400 103
    claimsf102 claimsf101 0 claimsf103 movesf103 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf104 : checkLine localChart 2400 104
    claimsf103 claimsf102 0 claimsf104 movesf104 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf107 : checkLine localChart 2400 107
    claimsf106 claimsf105 0 claimsf107 movesf107 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf108 : checkLine localChart 2400 108
    claimsf107 claimsf106 0 claimsf108 movesf108 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf111 : checkLine localChart 2400 111
    claimsf110 claimsf109 0 claimsf111 movesf111 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf112 : checkLine localChart 2400 112
    claimsf111 claimsf110 0 claimsf112 movesf112 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf115 : checkLine localChart 2400 115
    claimsf114 claimsf113 0 claimsf115 movesf115 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf116 : checkLine localChart 2400 116
    claimsf115 claimsf114 0 claimsf116 movesf116 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf119 : checkLine localChart 2400 119
    claimsf118 claimsf117 0 claimsf119 movesf119 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf120 : checkLine localChart 2400 120
    claimsf119 claimsf118 0 claimsf120 movesf120 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf123 : checkLine localChart 2400 123
    claimsf122 claimsf121 0 claimsf123 movesf123 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf124 : checkLine localChart 2400 124
    claimsf123 claimsf122 0 claimsf124 movesf124 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf127 : checkLine localChart 2400 127
    claimsf126 claimsf125 0 claimsf127 movesf127 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf128 : checkLine localChart 2400 128
    claimsf127 claimsf126 0 claimsf128 movesf128 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf131 : checkLine localChart 2400 131
    claimsf130 claimsf129 0 claimsf131 movesf131 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf132 : checkLine localChart 2400 132
    claimsf131 claimsf130 0 claimsf132 movesf132 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf135 : checkLine localChart 2400 135
    claimsf134 claimsf133 0 claimsf135 movesf135 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf136 : checkLine localChart 2400 136
    claimsf135 claimsf134 0 claimsf136 movesf136 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf139 : checkLine localChart 2400 139
    claimsf138 claimsf137 0 claimsf139 movesf139 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf140 : checkLine localChart 2400 140
    claimsf139 claimsf138 0 claimsf140 movesf140 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf143 : checkLine localChart 2400 143
    claimsf142 claimsf141 0 claimsf143 movesf143 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf144 : checkLine localChart 2400 144
    claimsf143 claimsf142 0 claimsf144 movesf144 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf147 : checkLine localChart 2400 147
    claimsf146 claimsf145 0 claimsf147 movesf147 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf148 : checkLine localChart 2400 148
    claimsf147 claimsf146 0 claimsf148 movesf148 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf152 : checkLine localChart 2400 152
    0 claimsf150 0 claimsf152 movesf152 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf156 : checkLine localChart 2400 156
    0 claimsf154 0 claimsf156 movesf156 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf160 : checkLine localChart 2400 160
    0 claimsf158 0 claimsf160 movesf160 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf164 : checkLine localChart 2400 164
    0 claimsf162 0 claimsf164 movesf164 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf168 : checkLine localChart 2400 168
    0 claimsf166 0 claimsf168 movesf168 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf174 : checkLine localChart 2400 174
    0 claimsf172 0 claimsf174 movesf174 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf176 : checkLine localChart 2400 176
    0 claimsf174 0 claimsf176 movesf176 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf180 : checkLine localChart 2400 180
    0 claimsf178 0 claimsf180 movesf180 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf182 : checkLine localChart 2400 182
    0 claimsf180 0 claimsf182 movesf182 = true := by
  decide +kernel

end CollatzLocal.Narrow.LiftReplay.Optimized
end
