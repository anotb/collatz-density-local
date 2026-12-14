module

public import Level.Count.Lift.LiftReplay
public import Level.Count.Lift.LiftOptimizedLedger

/-! Fixed arithmetic checks for 68168 requested budget entries. -/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay.Optimized

local notation "localChart" =>
  chart398

-- Each closed test reduces the selected arithmetic for up to 4095 entries.
set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf039 : checkLine localChart 2400 39
    0 0 claimsc039 claimsf039 movesf039 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf041 : checkLine localChart 2400 41
    claimsf040 claimsf039 claimsc041 claimsf041 movesf041 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf043 : checkLine localChart 2400 43
    claimsf042 claimsf041 claimsc043 claimsf043 movesf043 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf045 : checkLine localChart 2400 45
    claimsf044 claimsf043 claimsc045 claimsf045 movesf045 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf047 : checkLine localChart 2400 47
    claimsf046 claimsf045 claimsc047 claimsf047 movesf047 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf049 : checkLine localChart 2400 49
    claimsf048 claimsf047 claimsc049 claimsf049 movesf049 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf051 : checkLine localChart 2400 51
    claimsf050 claimsf049 claimsc051 claimsf051 movesf051 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf053 : checkLine localChart 2400 53
    claimsf052 claimsf051 claimsc053 claimsf053 movesf053 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf055 : checkLine localChart 2400 55
    claimsf054 claimsf053 claimsc055 claimsf055 movesf055 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf057 : checkLine localChart 2400 57
    claimsf056 claimsf055 claimsc057 claimsf057 movesf057 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf059 : checkLine localChart 2400 59
    claimsf058 claimsf057 claimsc059 claimsf059 movesf059 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf061 : checkLine localChart 2400 61
    claimsf060 claimsf059 claimsc061 claimsf061 movesf061 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf063 : checkLine localChart 2400 63
    claimsf062 claimsf061 claimsc063 claimsf063 movesf063 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf065 : checkLine localChart 2400 65
    claimsf064 claimsf063 claimsc065 claimsf065 movesf065 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf067 : checkLine localChart 2400 67
    claimsf066 claimsf065 0 claimsf067 movesf067 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf069 : checkLine localChart 2400 69
    claimsf068 claimsf067 0 claimsf069 movesf069 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf071 : checkLine localChart 2400 71
    claimsf070 claimsf069 0 claimsf071 movesf071 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf073 : checkLine localChart 2400 73
    claimsf072 claimsf071 0 claimsf073 movesf073 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf075 : checkLine localChart 2400 75
    claimsf074 claimsf073 0 claimsf075 movesf075 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf077 : checkLine localChart 2400 77
    claimsf076 claimsf075 0 claimsf077 movesf077 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf079 : checkLine localChart 2400 79
    claimsf078 claimsf077 0 claimsf079 movesf079 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf081 : checkLine localChart 2400 81
    claimsf080 claimsf079 0 claimsf081 movesf081 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf083 : checkLine localChart 2400 83
    claimsf082 claimsf081 0 claimsf083 movesf083 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf085 : checkLine localChart 2400 85
    claimsf084 claimsf083 0 claimsf085 movesf085 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf087 : checkLine localChart 2400 87
    claimsf086 claimsf085 0 claimsf087 movesf087 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf090 : checkLine localChart 2400 90
    claimsf089 claimsf088 0 claimsf090 movesf090 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf092 : checkLine localChart 2400 92
    claimsf091 claimsf090 0 claimsf092 movesf092 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf094 : checkLine localChart 2400 94
    claimsf093 claimsf092 0 claimsf094 movesf094 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf096 : checkLine localChart 2400 96
    claimsf095 claimsf094 0 claimsf096 movesf096 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf098 : checkLine localChart 2400 98
    claimsf097 claimsf096 0 claimsf098 movesf098 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf101 : checkLine localChart 2400 101
    claimsf100 claimsf099 0 claimsf101 movesf101 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf102 : checkLine localChart 2400 102
    claimsf101 claimsf100 0 claimsf102 movesf102 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf105 : checkLine localChart 2400 105
    claimsf104 claimsf103 0 claimsf105 movesf105 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf106 : checkLine localChart 2400 106
    claimsf105 claimsf104 0 claimsf106 movesf106 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf109 : checkLine localChart 2400 109
    claimsf108 claimsf107 0 claimsf109 movesf109 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf110 : checkLine localChart 2400 110
    claimsf109 claimsf108 0 claimsf110 movesf110 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf113 : checkLine localChart 2400 113
    claimsf112 claimsf111 0 claimsf113 movesf113 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf114 : checkLine localChart 2400 114
    claimsf113 claimsf112 0 claimsf114 movesf114 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf117 : checkLine localChart 2400 117
    claimsf116 claimsf115 0 claimsf117 movesf117 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf118 : checkLine localChart 2400 118
    claimsf117 claimsf116 0 claimsf118 movesf118 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf121 : checkLine localChart 2400 121
    claimsf120 claimsf119 0 claimsf121 movesf121 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf122 : checkLine localChart 2400 122
    claimsf121 claimsf120 0 claimsf122 movesf122 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf125 : checkLine localChart 2400 125
    claimsf124 claimsf123 0 claimsf125 movesf125 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf126 : checkLine localChart 2400 126
    claimsf125 claimsf124 0 claimsf126 movesf126 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf129 : checkLine localChart 2400 129
    claimsf128 claimsf127 0 claimsf129 movesf129 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf130 : checkLine localChart 2400 130
    claimsf129 claimsf128 0 claimsf130 movesf130 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf133 : checkLine localChart 2400 133
    claimsf132 claimsf131 0 claimsf133 movesf133 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf134 : checkLine localChart 2400 134
    claimsf133 claimsf132 0 claimsf134 movesf134 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf137 : checkLine localChart 2400 137
    claimsf136 claimsf135 0 claimsf137 movesf137 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf138 : checkLine localChart 2400 138
    claimsf137 claimsf136 0 claimsf138 movesf138 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf141 : checkLine localChart 2400 141
    claimsf140 claimsf139 0 claimsf141 movesf141 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf142 : checkLine localChart 2400 142
    claimsf141 claimsf140 0 claimsf142 movesf142 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf145 : checkLine localChart 2400 145
    claimsf144 claimsf143 0 claimsf145 movesf145 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf146 : checkLine localChart 2400 146
    claimsf145 claimsf144 0 claimsf146 movesf146 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf149 : checkLine localChart 2400 149
    claimsf148 claimsf147 0 claimsf149 movesf149 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf150 : checkLine localChart 2400 150
    claimsf149 claimsf148 0 claimsf150 movesf150 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf154 : checkLine localChart 2400 154
    0 claimsf152 0 claimsf154 movesf154 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf158 : checkLine localChart 2400 158
    0 claimsf156 0 claimsf158 movesf158 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf162 : checkLine localChart 2400 162
    0 claimsf160 0 claimsf162 movesf162 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf166 : checkLine localChart 2400 166
    0 claimsf164 0 claimsf166 movesf166 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf170 : checkLine localChart 2400 170
    0 claimsf168 0 claimsf170 movesf170 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf172 : checkLine localChart 2400 172
    0 claimsf170 0 claimsf172 movesf172 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Check up to 4095 independent integer cells by kernel reduction.
theorem acceptedf178 : checkLine localChart 2400 178
    0 claimsf176 0 claimsf178 movesf178 = true := by
  decide +kernel

end CollatzLocal.Narrow.LiftReplay.Optimized
end
