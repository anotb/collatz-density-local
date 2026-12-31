module
public import D37DeltaWinterFloorBase

/-! Split the arithmetic progressions until each leaf has a small
reduction tree. All the computations proceed within the kernel. -/
@[expose] public section
namespace CollatzLocal.WinterFloor.At23
set_option maxHeartbeats 15000000
set_option maxRecDepth 22000

private theorem fork0 (r n d a z : Nat) (he : z%2=0)
    (l : scan r n (d-3) a (z/2) = true)
    (u : scan r n (d+2) (3*a) ((3*(z+a)+1)/2) = true) :
    scan r (n+1) d a z = true := by
  rw [scan]
  by_cases h : d=0
  · rw [ite_eq_left h]
  rw [ite_eq_right h,ite_eq_left he,l,u]; rfl

private theorem fork1 (r n d a z : Nat) (he : z%2≠0)
    (l : scan r n (d-3) a ((z+a)/2) = true)
    (u : scan r n (d+2) (3*a) ((3*z+1)/2) = true) :
    scan r (n+1) d a z = true := by
  rw [scan]
  by_cases h : d=0
  · rw [ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right he,l,u]; rfl

private theorem f1 : scan 389 21 0 3 1 = true := by decide +kernel
private theorem f2 : scan 389 19 0 9 2 = true := by decide +kernel
private theorem f3 : scan 389 18 0 27 10 = true := by decide +kernel
private theorem f4 : scan 389 16 0 81 38 = true := by decide +kernel
private theorem f5 : scan 389 14 0 243 59 = true := by decide +kernel
private theorem f6 : scan 389 13 0 729 271 = true := by decide +kernel
private theorem f7 : scan 389 12 2 2187 2047 = true := by decide +kernel
private theorem f8 : scan 389 11 4 6561 4711 = true := by decide +kernel
private theorem f9 : scan 389 10 6 19683 2146 = true := by decide +kernel
private theorem f10 : scan 389 10 11 59049 35963 = true := by decide +kernel
private theorem f11 : scan 389 11 9 19683 4292 = true := fork0 389 10 9 19683 4292 (by decide) f9 f10
private theorem f12 : scan 389 12 7 6561 2861 = true := fork1 389 11 7 6561 2861 (by decide) f8 f11
private theorem f13 : scan 389 13 5 2187 1907 = true := fork1 389 12 5 2187 1907 (by decide) f7 f12
private theorem f14 : scan 389 14 3 729 542 = true := fork0 389 13 3 729 542 (by decide) f6 f13
private theorem f15 : scan 389 15 1 243 118 = true := fork0 389 14 1 243 118 (by decide) f5 f14
private theorem f16 : scan 389 13 0 729 362 = true := by decide +kernel
private theorem f17 : scan 389 12 2 2187 1090 = true := by decide +kernel
private theorem f18 : scan 389 11 4 6561 6556 = true := by decide +kernel
private theorem f19 : scan 389 10 6 19683 14755 = true := by decide +kernel
private theorem f20 : scan 389 10 11 59049 14741 = true := by decide +kernel
private theorem f21 : scan 389 11 9 19683 9827 = true := fork1 389 10 9 19683 9827 (by decide) f19 f20
private theorem f22 : scan 389 12 7 6561 6551 = true := fork1 389 11 7 6561 6551 (by decide) f18 f21
private theorem f23 : scan 389 13 5 2187 2180 = true := fork0 389 12 5 2187 2180 (by decide) f17 f22
private theorem f24 : scan 389 14 3 729 724 = true := fork0 389 13 3 729 724 (by decide) f16 f23
private theorem f25 : scan 389 12 2 2187 1910 = true := by decide +kernel
private theorem f26 : scan 389 11 4 6561 1225 = true := by decide +kernel
private theorem f27 : scan 389 10 6 19683 16600 = true := by decide +kernel
private theorem f28 : scan 389 10 11 59049 20276 = true := by decide +kernel
private theorem f29 : scan 389 11 9 19683 13517 = true := fork1 389 10 9 19683 13517 (by decide) f27 f28
private theorem f30 : scan 389 12 7 6561 2450 = true := fork0 389 11 7 6561 2450 (by decide) f26 f29
private theorem f31 : scan 389 13 5 2187 1633 = true := fork1 389 12 5 2187 1633 (by decide) f25 f30
private theorem f32 : scan 389 11 4 6561 2045 = true := by decide +kernel
private theorem f33 : scan 389 10 6 19683 17830 = true := by decide +kernel
private theorem f34 : scan 389 10 11 59049 23966 = true := by decide +kernel
private theorem f35 : scan 389 11 9 19683 15977 = true := fork1 389 10 9 19683 15977 (by decide) f33 f34
private theorem f36 : scan 389 12 7 6561 4090 = true := fork0 389 11 7 6561 4090 (by decide) f32 f35
private theorem f37 : scan 389 10 6 19683 5528 = true := by decide +kernel
private theorem f38 : scan 389 10 11 59049 46109 = true := by decide +kernel
private theorem f39 : scan 389 11 9 19683 11056 = true := fork0 389 10 9 19683 11056 (by decide) f37 f38
private theorem f40 : scan 389 10 11 59049 1822 = true := by decide +kernel
private theorem f41 : scan 389 9 13 177147 47020 = true := by decide +kernel
private theorem f42 : scan 389 9 18 531441 406781 = true := by decide +kernel
private theorem f43 : scan 389 10 16 177147 94040 = true := fork0 389 9 16 177147 94040 (by decide) f41 f42
private theorem f44 : scan 389 11 14 59049 3644 = true := fork0 389 10 14 59049 3644 (by decide) f40 f43
private theorem f45 : scan 389 12 12 19683 2429 = true := fork1 389 11 12 19683 2429 (by decide) f39 f44
private theorem f46 : scan 389 13 10 6561 1619 = true := fork1 389 12 10 6561 1619 (by decide) f36 f45
private theorem f47 : scan 389 14 8 2187 1079 = true := fork1 389 13 8 2187 1079 (by decide) f31 f46
private theorem f48 : scan 389 15 6 729 719 = true := fork1 389 14 6 729 719 (by decide) f24 f47
private theorem f49 : scan 389 16 4 243 236 = true := fork0 389 15 4 243 236 (by decide) f15 f48
private theorem f50 : scan 389 17 2 81 76 = true := fork0 389 16 2 81 76 (by decide) f4 f49
private theorem f51 : scan 389 14 0 243 226 = true := by decide +kernel
private theorem f52 : scan 389 13 0 729 157 = true := by decide +kernel
private theorem f53 : scan 389 12 2 2187 1876 = true := by decide +kernel
private theorem f54 : scan 389 11 4 6561 1174 = true := by decide +kernel
private theorem f55 : scan 389 10 6 19683 6682 = true := by decide +kernel
private theorem f56 : scan 389 10 11 59049 49571 = true := by decide +kernel
private theorem f57 : scan 389 11 9 19683 13364 = true := fork0 389 10 9 19683 13364 (by decide) f55 f56
private theorem f58 : scan 389 12 7 6561 2348 = true := fork0 389 11 7 6561 2348 (by decide) f54 f57
private theorem f59 : scan 389 13 5 2187 1565 = true := fork1 389 12 5 2187 1565 (by decide) f53 f58
private theorem f60 : scan 389 14 3 729 314 = true := fork0 389 13 3 729 314 (by decide) f52 f59
private theorem f61 : scan 389 15 1 243 209 = true := fork1 389 14 1 243 209 (by decide) f51 f60
private theorem f62 : scan 389 13 0 729 248 = true := by decide +kernel
private theorem f63 : scan 389 12 2 2187 919 = true := by decide +kernel
private theorem f64 : scan 389 11 4 6561 3019 = true := by decide +kernel
private theorem f65 : scan 389 10 6 19683 19291 = true := by decide +kernel
private theorem f66 : scan 389 10 11 59049 28349 = true := by decide +kernel
private theorem f67 : scan 389 11 9 19683 18899 = true := fork1 389 10 9 19683 18899 (by decide) f65 f66
private theorem f68 : scan 389 12 7 6561 6038 = true := fork0 389 11 7 6561 6038 (by decide) f64 f67
private theorem f69 : scan 389 13 5 2187 1838 = true := fork0 389 12 5 2187 1838 (by decide) f63 f68
private theorem f70 : scan 389 14 3 729 496 = true := fork0 389 13 3 729 496 (by decide) f62 f69
private theorem f71 : scan 389 12 2 2187 1739 = true := by decide +kernel
private theorem f72 : scan 389 11 4 6561 4249 = true := by decide +kernel
private theorem f73 : scan 389 10 6 19683 1453 = true := by decide +kernel
private theorem f74 : scan 389 10 11 59049 33884 = true := by decide +kernel
private theorem f75 : scan 389 11 9 19683 2906 = true := fork0 389 10 9 19683 2906 (by decide) f73 f74
private theorem f76 : scan 389 12 7 6561 1937 = true := fork1 389 11 7 6561 1937 (by decide) f72 f75
private theorem f77 : scan 389 13 5 2187 1291 = true := fork1 389 12 5 2187 1291 (by decide) f71 f76
private theorem f78 : scan 389 11 4 6561 5069 = true := by decide +kernel
private theorem f79 : scan 389 10 6 19683 2683 = true := by decide +kernel
private theorem f80 : scan 389 10 11 59049 37574 = true := by decide +kernel
private theorem f81 : scan 389 11 9 19683 5366 = true := fork0 389 10 9 19683 5366 (by decide) f79 f80
private theorem f82 : scan 389 12 7 6561 3577 = true := fork1 389 11 7 6561 3577 (by decide) f78 f81
private theorem f83 : scan 389 10 6 19683 10064 = true := by decide +kernel
private theorem f84 : scan 389 10 11 59049 668 = true := by decide +kernel
private theorem f85 : scan 389 11 9 19683 445 = true := fork1 389 10 9 19683 445 (by decide) f83 f84
private theorem f86 : scan 389 10 11 59049 15430 = true := by decide +kernel
private theorem f87 : scan 389 9 13 177147 67432 = true := by decide +kernel
private theorem f88 : scan 389 9 18 531441 468017 = true := by decide +kernel
private theorem f89 : scan 389 10 16 177147 134864 = true := fork0 389 9 16 177147 134864 (by decide) f87 f88
private theorem f90 : scan 389 11 14 59049 30860 = true := fork0 389 10 14 59049 30860 (by decide) f86 f89
private theorem f91 : scan 389 12 12 19683 890 = true := fork0 389 11 12 19683 890 (by decide) f85 f90
private theorem f92 : scan 389 13 10 6561 593 = true := fork1 389 12 10 6561 593 (by decide) f82 f91
private theorem f93 : scan 389 14 8 2187 395 = true := fork1 389 13 8 2187 395 (by decide) f77 f92
private theorem f94 : scan 389 15 6 729 263 = true := fork1 389 14 6 729 263 (by decide) f70 f93
private theorem f95 : scan 389 16 4 243 175 = true := fork1 389 15 4 243 175 (by decide) f61 f94
private theorem f96 : scan 389 13 0 729 658 = true := by decide +kernel
private theorem f97 : scan 389 12 2 2187 1534 = true := by decide +kernel
private theorem f98 : scan 389 11 4 6561 661 = true := by decide +kernel
private theorem f99 : scan 389 10 6 19683 15754 = true := by decide +kernel
private theorem f100 : scan 389 10 11 59049 17738 = true := by decide +kernel
private theorem f101 : scan 389 11 9 19683 11825 = true := fork1 389 10 9 19683 11825 (by decide) f99 f100
private theorem f102 : scan 389 12 7 6561 1322 = true := fork0 389 11 7 6561 1322 (by decide) f98 f101
private theorem f103 : scan 389 13 5 2187 881 = true := fork1 389 12 5 2187 881 (by decide) f97 f102
private theorem f104 : scan 389 14 3 729 587 = true := fork1 389 13 3 729 587 (by decide) f96 f103
private theorem f105 : scan 389 12 2 2187 167 = true := by decide +kernel
private theorem f106 : scan 389 11 4 6561 1891 = true := by decide +kernel
private theorem f107 : scan 389 10 6 19683 17599 = true := by decide +kernel
private theorem f108 : scan 389 10 11 59049 23273 = true := by decide +kernel
private theorem f109 : scan 389 11 9 19683 15515 = true := fork1 389 10 9 19683 15515 (by decide) f107 f108
private theorem f110 : scan 389 12 7 6561 3782 = true := fork0 389 11 7 6561 3782 (by decide) f106 f109
private theorem f111 : scan 389 13 5 2187 334 = true := fork0 389 12 5 2187 334 (by decide) f105 f110
private theorem f112 : scan 389 11 4 6561 2711 = true := by decide +kernel
private theorem f113 : scan 389 10 6 19683 18829 = true := by decide +kernel
private theorem f114 : scan 389 10 11 59049 26963 = true := by decide +kernel
private theorem f115 : scan 389 11 9 19683 17975 = true := fork1 389 10 9 19683 17975 (by decide) f113 f114
private theorem f116 : scan 389 12 7 6561 5422 = true := fork0 389 11 7 6561 5422 (by decide) f112 f115
private theorem f117 : scan 389 10 6 19683 6527 = true := by decide +kernel
private theorem f118 : scan 389 10 11 59049 49106 = true := by decide +kernel
private theorem f119 : scan 389 11 9 19683 13054 = true := fork0 389 10 9 19683 13054 (by decide) f117 f118
private theorem f120 : scan 389 10 11 59049 4819 = true := by decide +kernel
private theorem f121 : scan 389 9 13 177147 140089 = true := by decide +kernel
private theorem f122 : scan 389 9 18 531441 154547 = true := by decide +kernel
private theorem f123 : scan 389 10 16 177147 103031 = true := fork1 389 9 16 177147 103031 (by decide) f121 f122
private theorem f124 : scan 389 11 14 59049 9638 = true := fork0 389 10 14 59049 9638 (by decide) f120 f123
private theorem f125 : scan 389 12 12 19683 6425 = true := fork1 389 11 12 19683 6425 (by decide) f119 f124
private theorem f126 : scan 389 13 10 6561 4283 = true := fork1 389 12 10 6561 4283 (by decide) f116 f125
private theorem f127 : scan 389 14 8 2187 668 = true := fork0 389 13 8 2187 668 (by decide) f111 f126
private theorem f128 : scan 389 15 6 729 445 = true := fork1 389 14 6 729 445 (by decide) f104 f127
private theorem f129 : scan 389 12 2 2187 577 = true := by decide +kernel
private theorem f130 : scan 389 11 4 6561 2506 = true := by decide +kernel
private theorem f131 : scan 389 10 6 19683 8680 = true := by decide +kernel
private theorem f132 : scan 389 10 11 59049 55565 = true := by decide +kernel
private theorem f133 : scan 389 11 9 19683 17360 = true := fork0 389 10 9 19683 17360 (by decide) f131 f132
private theorem f134 : scan 389 12 7 6561 5012 = true := fork0 389 11 7 6561 5012 (by decide) f130 f133
private theorem f135 : scan 389 13 5 2187 1154 = true := fork0 389 12 5 2187 1154 (by decide) f129 f134
private theorem f136 : scan 389 11 4 6561 3326 = true := by decide +kernel
private theorem f137 : scan 389 10 6 19683 9910 = true := by decide +kernel
private theorem f138 : scan 389 10 11 59049 206 = true := by decide +kernel
private theorem f139 : scan 389 11 9 19683 137 = true := fork1 389 10 9 19683 137 (by decide) f137 f138
private theorem f140 : scan 389 12 7 6561 91 = true := fork1 389 11 7 6561 91 (by decide) f136 f139
private theorem f141 : scan 389 10 6 19683 17291 = true := by decide +kernel
private theorem f142 : scan 389 10 11 59049 22349 = true := by decide +kernel
private theorem f143 : scan 389 11 9 19683 14899 = true := fork1 389 10 9 19683 14899 (by decide) f141 f142
private theorem f144 : scan 389 10 11 59049 37111 = true := by decide +kernel
private theorem f145 : scan 389 9 13 177147 11380 = true := by decide +kernel
private theorem f146 : scan 389 9 18 531441 299861 = true := by decide +kernel
private theorem f147 : scan 389 10 16 177147 22760 = true := fork0 389 9 16 177147 22760 (by decide) f145 f146
private theorem f148 : scan 389 11 14 59049 15173 = true := fork1 389 10 14 59049 15173 (by decide) f144 f147
private theorem f149 : scan 389 12 12 19683 10115 = true := fork1 389 11 12 19683 10115 (by decide) f143 f148
private theorem f150 : scan 389 13 10 6561 182 = true := fork0 389 12 10 6561 182 (by decide) f140 f149
private theorem f151 : scan 389 14 8 2187 121 = true := fork1 389 13 8 2187 121 (by decide) f135 f150
private theorem f152 : scan 389 11 4 6561 3736 = true := by decide +kernel
private theorem f153 : scan 389 10 6 19683 10525 = true := by decide +kernel
private theorem f154 : scan 389 10 11 59049 2051 = true := by decide +kernel
private theorem f155 : scan 389 11 9 19683 1367 = true := fork1 389 10 9 19683 1367 (by decide) f153 f154
private theorem f156 : scan 389 12 7 6561 911 = true := fork1 389 11 7 6561 911 (by decide) f152 f155
private theorem f157 : scan 389 10 6 19683 17906 = true := by decide +kernel
private theorem f158 : scan 389 10 11 59049 24194 = true := by decide +kernel
private theorem f159 : scan 389 11 9 19683 16129 = true := fork1 389 10 9 19683 16129 (by decide) f157 f158
private theorem f160 : scan 389 10 11 59049 38956 = true := by decide +kernel
private theorem f161 : scan 389 9 13 177147 102721 = true := by decide +kernel
private theorem f162 : scan 389 9 18 531441 42443 = true := by decide +kernel
private theorem f163 : scan 389 10 16 177147 28295 = true := fork1 389 9 16 177147 28295 (by decide) f161 f162
private theorem f164 : scan 389 11 14 59049 18863 = true := fork1 389 10 14 59049 18863 (by decide) f160 f163
private theorem f165 : scan 389 12 12 19683 12575 = true := fork1 389 11 12 19683 12575 (by decide) f159 f164
private theorem f166 : scan 389 13 10 6561 1822 = true := fork0 389 12 10 6561 1822 (by decide) f156 f165
private theorem f167 : scan 389 10 6 19683 11755 = true := by decide +kernel
private theorem f168 : scan 389 10 11 59049 5741 = true := by decide +kernel
private theorem f169 : scan 389 11 9 19683 3827 = true := fork1 389 10 9 19683 3827 (by decide) f167 f168
private theorem f170 : scan 389 10 11 59049 20503 = true := by decide +kernel
private theorem f171 : scan 389 9 13 177147 163615 = true := by decide +kernel
private theorem f172 : scan 389 9 18 531441 225125 = true := by decide +kernel
private theorem f173 : scan 389 10 16 177147 150083 = true := fork1 389 9 16 177147 150083 (by decide) f171 f172
private theorem f174 : scan 389 11 14 59049 41006 = true := fork0 389 10 14 59049 41006 (by decide) f170 f173
private theorem f175 : scan 389 12 12 19683 7654 = true := fork0 389 11 12 19683 7654 (by decide) f169 f174
private theorem f176 : scan 389 10 11 59049 27884 = true := by decide +kernel
private theorem f177 : scan 389 9 13 177147 86113 = true := by decide +kernel
private theorem f178 : scan 389 9 18 531441 524060 = true := by decide +kernel
private theorem f179 : scan 389 10 16 177147 172226 = true := fork0 389 9 16 177147 172226 (by decide) f177 f178
private theorem f180 : scan 389 11 14 59049 55768 = true := fork0 389 10 14 59049 55768 (by decide) f176 f179
private theorem f181 : scan 389 9 13 177147 152543 = true := by decide +kernel
private theorem f182 : scan 389 9 18 531441 191909 = true := by decide +kernel
private theorem f183 : scan 389 10 16 177147 127939 = true := fork1 389 9 16 177147 127939 (by decide) f181 f182
private theorem f184 : scan 389 9 18 531441 324769 = true := by decide +kernel
private theorem f185 : scan 389 8 20 1594323 88573 = true := by decide +kernel
private theorem f186 : scan 389 8 25 4782969 2657204 = true := by decide +kernel
private theorem f187 : scan 389 9 23 1594323 177146 = true := fork0 389 8 23 1594323 177146 (by decide) f185 f186
private theorem f188 : scan 389 10 21 531441 118097 = true := fork1 389 9 21 531441 118097 (by decide) f184 f187
private theorem f189 : scan 389 11 19 177147 78731 = true := fork1 389 10 19 177147 78731 (by decide) f183 f188
private theorem f190 : scan 389 12 17 59049 52487 = true := fork1 389 11 17 59049 52487 (by decide) f180 f189
private theorem f191 : scan 389 13 15 19683 15308 = true := fork0 389 12 15 19683 15308 (by decide) f175 f190
private theorem f192 : scan 389 14 13 6561 3644 = true := fork0 389 13 13 6561 3644 (by decide) f166 f191
private theorem f193 : scan 389 15 11 2187 242 = true := fork0 389 14 11 2187 242 (by decide) f151 f192
private theorem f194 : scan 389 16 9 729 161 = true := fork1 389 15 9 729 161 (by decide) f128 f193
private theorem f195 : scan 389 17 7 243 107 = true := fork1 389 16 7 243 107 (by decide) f95 f194
private theorem f196 : scan 389 18 5 81 71 = true := fork1 389 17 5 81 71 (by decide) f50 f195
private theorem f197 : scan 389 19 3 27 20 = true := fork0 389 18 3 27 20 (by decide) f3 f196
private theorem f198 : scan 389 20 1 9 4 = true := fork0 389 19 1 9 4 (by decide) f2 f197
private theorem f199 : scan 389 18 0 27 20 = true := by decide +kernel
private theorem f200 : scan 389 16 0 81 5 = true := by decide +kernel
private theorem f201 : scan 389 14 0 243 95 = true := by decide +kernel
private theorem f202 : scan 389 13 0 729 325 = true := by decide +kernel
private theorem f203 : scan 389 12 2 2187 2128 = true := by decide +kernel
private theorem f204 : scan 389 11 4 6561 1552 = true := by decide +kernel
private theorem f205 : scan 389 10 6 19683 7249 = true := by decide +kernel
private theorem f206 : scan 389 10 11 59049 51272 = true := by decide +kernel
private theorem f207 : scan 389 11 9 19683 14498 = true := fork0 389 10 9 19683 14498 (by decide) f205 f206
private theorem f208 : scan 389 12 7 6561 3104 = true := fork0 389 11 7 6561 3104 (by decide) f204 f207
private theorem f209 : scan 389 13 5 2187 2069 = true := fork1 389 12 5 2187 2069 (by decide) f203 f208
private theorem f210 : scan 389 14 3 729 650 = true := fork0 389 13 3 729 650 (by decide) f202 f209
private theorem f211 : scan 389 15 1 243 190 = true := fork0 389 14 1 243 190 (by decide) f201 f210
private theorem f212 : scan 389 13 0 729 416 = true := by decide +kernel
private theorem f213 : scan 389 12 2 2187 1171 = true := by decide +kernel
private theorem f214 : scan 389 11 4 6561 3397 = true := by decide +kernel
private theorem f215 : scan 389 10 6 19683 175 = true := by decide +kernel
private theorem f216 : scan 389 10 11 59049 30050 = true := by decide +kernel
private theorem f217 : scan 389 11 9 19683 350 = true := fork0 389 10 9 19683 350 (by decide) f215 f216
private theorem f218 : scan 389 12 7 6561 233 = true := fork1 389 11 7 6561 233 (by decide) f214 f217
private theorem f219 : scan 389 13 5 2187 155 = true := fork1 389 12 5 2187 155 (by decide) f213 f218
private theorem f220 : scan 389 14 3 729 103 = true := fork1 389 13 3 729 103 (by decide) f212 f219
private theorem f221 : scan 389 12 2 2187 1991 = true := by decide +kernel
private theorem f222 : scan 389 11 4 6561 4627 = true := by decide +kernel
private theorem f223 : scan 389 10 6 19683 2020 = true := by decide +kernel
private theorem f224 : scan 389 10 11 59049 35585 = true := by decide +kernel
private theorem f225 : scan 389 11 9 19683 4040 = true := fork0 389 10 9 19683 4040 (by decide) f223 f224
private theorem f226 : scan 389 12 7 6561 2693 = true := fork1 389 11 7 6561 2693 (by decide) f222 f225
private theorem f227 : scan 389 13 5 2187 1795 = true := fork1 389 12 5 2187 1795 (by decide) f221 f226
private theorem f228 : scan 389 11 4 6561 5447 = true := by decide +kernel
private theorem f229 : scan 389 10 6 19683 3250 = true := by decide +kernel
private theorem f230 : scan 389 10 11 59049 39275 = true := by decide +kernel
private theorem f231 : scan 389 11 9 19683 6500 = true := fork0 389 10 9 19683 6500 (by decide) f229 f230
private theorem f232 : scan 389 12 7 6561 4333 = true := fork1 389 11 7 6561 4333 (by decide) f228 f231
private theorem f233 : scan 389 10 6 19683 10631 = true := by decide +kernel
private theorem f234 : scan 389 10 11 59049 2369 = true := by decide +kernel
private theorem f235 : scan 389 11 9 19683 1579 = true := fork1 389 10 9 19683 1579 (by decide) f233 f234
private theorem f236 : scan 389 10 11 59049 17131 = true := by decide +kernel
private theorem f237 : scan 389 9 13 177147 158557 = true := by decide +kernel
private theorem f238 : scan 389 9 18 531441 209951 = true := by decide +kernel
private theorem f239 : scan 389 10 16 177147 139967 = true := fork1 389 9 16 177147 139967 (by decide) f237 f238
private theorem f240 : scan 389 11 14 59049 34262 = true := fork0 389 10 14 59049 34262 (by decide) f236 f239
private theorem f241 : scan 389 12 12 19683 3158 = true := fork0 389 11 12 19683 3158 (by decide) f235 f240
private theorem f242 : scan 389 13 10 6561 2105 = true := fork1 389 12 10 6561 2105 (by decide) f232 f241
private theorem f243 : scan 389 14 8 2187 1403 = true := fork1 389 13 8 2187 1403 (by decide) f227 f242
private theorem f244 : scan 389 15 6 729 206 = true := fork0 389 14 6 729 206 (by decide) f220 f243
private theorem f245 : scan 389 16 4 243 137 = true := fork1 389 15 4 243 137 (by decide) f211 f244
private theorem f246 : scan 389 17 2 81 10 = true := fork0 389 16 2 81 10 (by decide) f200 f245
private theorem f247 : scan 389 14 0 243 19 = true := by decide +kernel
private theorem f248 : scan 389 13 0 729 211 = true := by decide +kernel
private theorem f249 : scan 389 12 2 2187 1957 = true := by decide +kernel
private theorem f250 : scan 389 11 4 6561 4576 = true := by decide +kernel
private theorem f251 : scan 389 10 6 19683 11785 = true := by decide +kernel
private theorem f252 : scan 389 10 11 59049 5831 = true := by decide +kernel
private theorem f253 : scan 389 11 9 19683 3887 = true := fork1 389 10 9 19683 3887 (by decide) f251 f252
private theorem f254 : scan 389 12 7 6561 2591 = true := fork1 389 11 7 6561 2591 (by decide) f250 f253
private theorem f255 : scan 389 13 5 2187 1727 = true := fork1 389 12 5 2187 1727 (by decide) f249 f254
private theorem f256 : scan 389 14 3 729 422 = true := fork0 389 13 3 729 422 (by decide) f248 f255
private theorem f257 : scan 389 15 1 243 38 = true := fork0 389 14 1 243 38 (by decide) f247 f256
private theorem f258 : scan 389 13 0 729 302 = true := by decide +kernel
private theorem f259 : scan 389 12 2 2187 1000 = true := by decide +kernel
private theorem f260 : scan 389 11 4 6561 6421 = true := by decide +kernel
private theorem f261 : scan 389 10 6 19683 4711 = true := by decide +kernel
private theorem f262 : scan 389 10 11 59049 43658 = true := by decide +kernel
private theorem f263 : scan 389 11 9 19683 9422 = true := fork0 389 10 9 19683 9422 (by decide) f261 f262
private theorem f264 : scan 389 12 7 6561 6281 = true := fork1 389 11 7 6561 6281 (by decide) f260 f263
private theorem f265 : scan 389 13 5 2187 2000 = true := fork0 389 12 5 2187 2000 (by decide) f259 f264
private theorem f266 : scan 389 14 3 729 604 = true := fork0 389 13 3 729 604 (by decide) f258 f265
private theorem f267 : scan 389 12 2 2187 1820 = true := by decide +kernel
private theorem f268 : scan 389 11 4 6561 1090 = true := by decide +kernel
private theorem f269 : scan 389 10 6 19683 6556 = true := by decide +kernel
private theorem f270 : scan 389 10 11 59049 49193 = true := by decide +kernel
private theorem f271 : scan 389 11 9 19683 13112 = true := fork0 389 10 9 19683 13112 (by decide) f269 f270
private theorem f272 : scan 389 12 7 6561 2180 = true := fork0 389 11 7 6561 2180 (by decide) f268 f271
private theorem f273 : scan 389 13 5 2187 1453 = true := fork1 389 12 5 2187 1453 (by decide) f267 f272
private theorem f274 : scan 389 11 4 6561 1910 = true := by decide +kernel
private theorem f275 : scan 389 10 6 19683 7786 = true := by decide +kernel
private theorem f276 : scan 389 10 11 59049 52883 = true := by decide +kernel
private theorem f277 : scan 389 11 9 19683 15572 = true := fork0 389 10 9 19683 15572 (by decide) f275 f276
private theorem f278 : scan 389 12 7 6561 3820 = true := fork0 389 11 7 6561 3820 (by decide) f274 f277
private theorem f279 : scan 389 10 6 19683 15167 = true := by decide +kernel
private theorem f280 : scan 389 10 11 59049 15977 = true := by decide +kernel
private theorem f281 : scan 389 11 9 19683 10651 = true := fork1 389 10 9 19683 10651 (by decide) f279 f280
private theorem f282 : scan 389 10 11 59049 30739 = true := by decide +kernel
private theorem f283 : scan 389 9 13 177147 1822 = true := by decide +kernel
private theorem f284 : scan 389 9 18 531441 271187 = true := by decide +kernel
private theorem f285 : scan 389 10 16 177147 3644 = true := fork0 389 9 16 177147 3644 (by decide) f283 f284
private theorem f286 : scan 389 11 14 59049 2429 = true := fork1 389 10 14 59049 2429 (by decide) f282 f285
private theorem f287 : scan 389 12 12 19683 1619 = true := fork1 389 11 12 19683 1619 (by decide) f281 f286
private theorem f288 : scan 389 13 10 6561 1079 = true := fork1 389 12 10 6561 1079 (by decide) f278 f287
private theorem f289 : scan 389 14 8 2187 719 = true := fork1 389 13 8 2187 719 (by decide) f273 f288
private theorem f290 : scan 389 15 6 729 479 = true := fork1 389 14 6 729 479 (by decide) f266 f289
private theorem f291 : scan 389 16 4 243 76 = true := fork0 389 15 4 243 76 (by decide) f257 f290
private theorem f292 : scan 389 13 0 729 712 = true := by decide +kernel
private theorem f293 : scan 389 12 2 2187 1615 = true := by decide +kernel
private theorem f294 : scan 389 11 4 6561 4063 = true := by decide +kernel
private theorem f295 : scan 389 10 6 19683 1174 = true := by decide +kernel
private theorem f296 : scan 389 10 11 59049 33047 = true := by decide +kernel
private theorem f297 : scan 389 11 9 19683 2348 = true := fork0 389 10 9 19683 2348 (by decide) f295 f296
private theorem f298 : scan 389 12 7 6561 1565 = true := fork1 389 11 7 6561 1565 (by decide) f294 f297
private theorem f299 : scan 389 13 5 2187 1043 = true := fork1 389 12 5 2187 1043 (by decide) f293 f298
private theorem f300 : scan 389 14 3 729 695 = true := fork1 389 13 3 729 695 (by decide) f292 f299
private theorem f301 : scan 389 12 2 2187 248 = true := by decide +kernel
private theorem f302 : scan 389 11 4 6561 5293 = true := by decide +kernel
private theorem f303 : scan 389 10 6 19683 3019 = true := by decide +kernel
private theorem f304 : scan 389 10 11 59049 38582 = true := by decide +kernel
private theorem f305 : scan 389 11 9 19683 6038 = true := fork0 389 10 9 19683 6038 (by decide) f303 f304
private theorem f306 : scan 389 12 7 6561 4025 = true := fork1 389 11 7 6561 4025 (by decide) f302 f305
private theorem f307 : scan 389 13 5 2187 496 = true := fork0 389 12 5 2187 496 (by decide) f301 f306
private theorem f308 : scan 389 11 4 6561 6113 = true := by decide +kernel
private theorem f309 : scan 389 10 6 19683 4249 = true := by decide +kernel
private theorem f310 : scan 389 10 11 59049 42272 = true := by decide +kernel
private theorem f311 : scan 389 11 9 19683 8498 = true := fork0 389 10 9 19683 8498 (by decide) f309 f310
private theorem f312 : scan 389 12 7 6561 5665 = true := fork1 389 11 7 6561 5665 (by decide) f308 f311
private theorem f313 : scan 389 10 6 19683 11630 = true := by decide +kernel
private theorem f314 : scan 389 10 11 59049 5366 = true := by decide +kernel
private theorem f315 : scan 389 11 9 19683 3577 = true := fork1 389 10 9 19683 3577 (by decide) f313 f314
private theorem f316 : scan 389 10 11 59049 20128 = true := by decide +kernel
private theorem f317 : scan 389 9 13 177147 74479 = true := by decide +kernel
private theorem f318 : scan 389 9 18 531441 489158 = true := by decide +kernel
private theorem f319 : scan 389 10 16 177147 148958 = true := fork0 389 9 16 177147 148958 (by decide) f317 f318
private theorem f320 : scan 389 11 14 59049 40256 = true := fork0 389 10 14 59049 40256 (by decide) f316 f319
private theorem f321 : scan 389 12 12 19683 7154 = true := fork0 389 11 12 19683 7154 (by decide) f315 f320
private theorem f322 : scan 389 13 10 6561 4769 = true := fork1 389 12 10 6561 4769 (by decide) f312 f321
private theorem f323 : scan 389 14 8 2187 992 = true := fork0 389 13 8 2187 992 (by decide) f307 f322
private theorem f324 : scan 389 15 6 729 661 = true := fork1 389 14 6 729 661 (by decide) f300 f323
private theorem f325 : scan 389 12 2 2187 658 = true := by decide +kernel
private theorem f326 : scan 389 11 4 6561 5908 = true := by decide +kernel
private theorem f327 : scan 389 10 6 19683 13783 = true := by decide +kernel
private theorem f328 : scan 389 10 11 59049 11825 = true := by decide +kernel
private theorem f329 : scan 389 11 9 19683 7883 = true := fork1 389 10 9 19683 7883 (by decide) f327 f328
private theorem f330 : scan 389 12 7 6561 5255 = true := fork1 389 11 7 6561 5255 (by decide) f326 f329
private theorem f331 : scan 389 13 5 2187 1316 = true := fork0 389 12 5 2187 1316 (by decide) f325 f330
private theorem f332 : scan 389 11 4 6561 167 = true := by decide +kernel
private theorem f333 : scan 389 10 6 19683 15013 = true := by decide +kernel
private theorem f334 : scan 389 10 11 59049 15515 = true := by decide +kernel
private theorem f335 : scan 389 11 9 19683 10343 = true := fork1 389 10 9 19683 10343 (by decide) f333 f334
private theorem f336 : scan 389 12 7 6561 334 = true := fork0 389 11 7 6561 334 (by decide) f332 f335
private theorem f337 : scan 389 10 6 19683 2711 = true := by decide +kernel
private theorem f338 : scan 389 10 11 59049 37658 = true := by decide +kernel
private theorem f339 : scan 389 11 9 19683 5422 = true := fork0 389 10 9 19683 5422 (by decide) f337 f338
private theorem f340 : scan 389 10 11 59049 52420 = true := by decide +kernel
private theorem f341 : scan 389 9 13 177147 122917 = true := by decide +kernel
private theorem f342 : scan 389 9 18 531441 103031 = true := by decide +kernel
private theorem f343 : scan 389 10 16 177147 68687 = true := fork1 389 9 16 177147 68687 (by decide) f341 f342
private theorem f344 : scan 389 11 14 59049 45791 = true := fork1 389 10 14 59049 45791 (by decide) f340 f343
private theorem f345 : scan 389 12 12 19683 10844 = true := fork0 389 11 12 19683 10844 (by decide) f339 f344
private theorem f346 : scan 389 13 10 6561 668 = true := fork0 389 12 10 6561 668 (by decide) f336 f345
private theorem f347 : scan 389 14 8 2187 445 = true := fork1 389 13 8 2187 445 (by decide) f331 f346
private theorem f348 : scan 389 11 4 6561 577 = true := by decide +kernel
private theorem f349 : scan 389 10 6 19683 15628 = true := by decide +kernel
private theorem f350 : scan 389 10 11 59049 17360 = true := by decide +kernel
private theorem f351 : scan 389 11 9 19683 11573 = true := fork1 389 10 9 19683 11573 (by decide) f349 f350
private theorem f352 : scan 389 12 7 6561 1154 = true := fork0 389 11 7 6561 1154 (by decide) f348 f351
private theorem f353 : scan 389 10 6 19683 3326 = true := by decide +kernel
private theorem f354 : scan 389 10 11 59049 39503 = true := by decide +kernel
private theorem f355 : scan 389 11 9 19683 6652 = true := fork0 389 10 9 19683 6652 (by decide) f353 f354
private theorem f356 : scan 389 10 11 59049 54265 = true := by decide +kernel
private theorem f357 : scan 389 9 13 177147 37111 = true := by decide +kernel
private theorem f358 : scan 389 9 18 531441 377054 = true := by decide +kernel
private theorem f359 : scan 389 10 16 177147 74222 = true := fork0 389 9 16 177147 74222 (by decide) f357 f358
private theorem f360 : scan 389 11 14 59049 49481 = true := fork1 389 10 14 59049 49481 (by decide) f356 f359
private theorem f361 : scan 389 12 12 19683 13304 = true := fork0 389 11 12 19683 13304 (by decide) f355 f360
private theorem f362 : scan 389 13 10 6561 2308 = true := fork0 389 12 10 6561 2308 (by decide) f352 f361
private theorem f363 : scan 389 10 6 19683 16858 = true := by decide +kernel
private theorem f364 : scan 389 10 11 59049 21050 = true := by decide +kernel
private theorem f365 : scan 389 11 9 19683 14033 = true := fork1 389 10 9 19683 14033 (by decide) f363 f364
private theorem f366 : scan 389 10 11 59049 35812 = true := by decide +kernel
private theorem f367 : scan 389 9 13 177147 98005 = true := by decide +kernel
private theorem f368 : scan 389 9 18 531441 28295 = true := by decide +kernel
private theorem f369 : scan 389 10 16 177147 18863 = true := fork1 389 9 16 177147 18863 (by decide) f367 f368
private theorem f370 : scan 389 11 14 59049 12575 = true := fork1 389 10 14 59049 12575 (by decide) f366 f369
private theorem f371 : scan 389 12 12 19683 8383 = true := fork1 389 11 12 19683 8383 (by decide) f365 f370
private theorem f372 : scan 389 10 11 59049 43193 = true := by decide +kernel
private theorem f373 : scan 389 9 13 177147 20503 = true := by decide +kernel
private theorem f374 : scan 389 9 18 531441 327230 = true := by decide +kernel
private theorem f375 : scan 389 10 16 177147 41006 = true := fork0 389 9 16 177147 41006 (by decide) f373 f374
private theorem f376 : scan 389 11 14 59049 27337 = true := fork1 389 10 14 59049 27337 (by decide) f372 f375
private theorem f377 : scan 389 9 13 177147 86933 = true := by decide +kernel
private theorem f378 : scan 389 9 18 531441 526520 = true := by decide +kernel
private theorem f379 : scan 389 10 16 177147 173866 = true := fork0 389 9 16 177147 173866 (by decide) f377 f378
private theorem f380 : scan 389 9 18 531441 127939 = true := by decide +kernel
private theorem f381 : scan 389 8 20 1594323 1387651 = true := by decide +kernel
private theorem f382 : scan 389 8 25 4782969 1771469 = true := by decide +kernel
private theorem f383 : scan 389 9 23 1594323 1180979 = true := fork1 389 8 23 1594323 1180979 (by decide) f381 f382
private theorem f384 : scan 389 10 21 531441 255878 = true := fork0 389 9 21 531441 255878 (by decide) f380 f383
private theorem f385 : scan 389 11 19 177147 170585 = true := fork1 389 10 19 177147 170585 (by decide) f379 f384
private theorem f386 : scan 389 12 17 59049 54674 = true := fork0 389 11 17 59049 54674 (by decide) f376 f385
private theorem f387 : scan 389 13 15 19683 16766 = true := fork0 389 12 15 19683 16766 (by decide) f371 f386
private theorem f388 : scan 389 14 13 6561 4616 = true := fork0 389 13 13 6561 4616 (by decide) f362 f387
private theorem f389 : scan 389 15 11 2187 890 = true := fork0 389 14 11 2187 890 (by decide) f347 f388
private theorem f390 : scan 389 16 9 729 593 = true := fork1 389 15 9 729 593 (by decide) f324 f389
private theorem f391 : scan 389 17 7 243 152 = true := fork0 389 16 7 243 152 (by decide) f291 f390
private theorem f392 : scan 389 18 5 81 20 = true := fork0 389 17 5 81 20 (by decide) f246 f391
private theorem f393 : scan 389 19 3 27 13 = true := fork1 389 18 3 27 13 (by decide) f199 f392
private theorem f394 : scan 389 16 0 81 10 = true := by decide +kernel
private theorem f395 : scan 389 14 0 243 38 = true := by decide +kernel
private theorem f396 : scan 389 13 0 729 604 = true := by decide +kernel
private theorem f397 : scan 389 12 2 2187 1453 = true := by decide +kernel
private theorem f398 : scan 389 11 4 6561 3820 = true := by decide +kernel
private theorem f399 : scan 389 10 6 19683 10651 = true := by decide +kernel
private theorem f400 : scan 389 10 11 59049 2429 = true := by decide +kernel
private theorem f401 : scan 389 11 9 19683 1619 = true := fork1 389 10 9 19683 1619 (by decide) f399 f400
private theorem f402 : scan 389 12 7 6561 1079 = true := fork1 389 11 7 6561 1079 (by decide) f398 f401
private theorem f403 : scan 389 13 5 2187 719 = true := fork1 389 12 5 2187 719 (by decide) f397 f402
private theorem f404 : scan 389 14 3 729 479 = true := fork1 389 13 3 729 479 (by decide) f396 f403
private theorem f405 : scan 389 15 1 243 76 = true := fork0 389 14 1 243 76 (by decide) f395 f404
private theorem f406 : scan 389 13 0 729 695 = true := by decide +kernel
private theorem f407 : scan 389 12 2 2187 496 = true := by decide +kernel
private theorem f408 : scan 389 11 4 6561 5665 = true := by decide +kernel
private theorem f409 : scan 389 10 6 19683 3577 = true := by decide +kernel
private theorem f410 : scan 389 10 11 59049 40256 = true := by decide +kernel
private theorem f411 : scan 389 11 9 19683 7154 = true := fork0 389 10 9 19683 7154 (by decide) f409 f410
private theorem f412 : scan 389 12 7 6561 4769 = true := fork1 389 11 7 6561 4769 (by decide) f408 f411
private theorem f413 : scan 389 13 5 2187 992 = true := fork0 389 12 5 2187 992 (by decide) f407 f412
private theorem f414 : scan 389 14 3 729 661 = true := fork1 389 13 3 729 661 (by decide) f406 f413
private theorem f415 : scan 389 12 2 2187 1316 = true := by decide +kernel
private theorem f416 : scan 389 11 4 6561 334 = true := by decide +kernel
private theorem f417 : scan 389 10 6 19683 5422 = true := by decide +kernel
private theorem f418 : scan 389 10 11 59049 45791 = true := by decide +kernel
private theorem f419 : scan 389 11 9 19683 10844 = true := fork0 389 10 9 19683 10844 (by decide) f417 f418
private theorem f420 : scan 389 12 7 6561 668 = true := fork0 389 11 7 6561 668 (by decide) f416 f419
private theorem f421 : scan 389 13 5 2187 445 = true := fork1 389 12 5 2187 445 (by decide) f415 f420
private theorem f422 : scan 389 11 4 6561 1154 = true := by decide +kernel
private theorem f423 : scan 389 10 6 19683 6652 = true := by decide +kernel
private theorem f424 : scan 389 10 11 59049 49481 = true := by decide +kernel
private theorem f425 : scan 389 11 9 19683 13304 = true := fork0 389 10 9 19683 13304 (by decide) f423 f424
private theorem f426 : scan 389 12 7 6561 2308 = true := fork0 389 11 7 6561 2308 (by decide) f422 f425
private theorem f427 : scan 389 10 6 19683 14033 = true := by decide +kernel
private theorem f428 : scan 389 10 11 59049 12575 = true := by decide +kernel
private theorem f429 : scan 389 11 9 19683 8383 = true := fork1 389 10 9 19683 8383 (by decide) f427 f428
private theorem f430 : scan 389 10 11 59049 27337 = true := by decide +kernel
private theorem f431 : scan 389 9 13 177147 173866 = true := by decide +kernel
private theorem f432 : scan 389 9 18 531441 255878 = true := by decide +kernel
private theorem f433 : scan 389 10 16 177147 170585 = true := fork1 389 9 16 177147 170585 (by decide) f431 f432
private theorem f434 : scan 389 11 14 59049 54674 = true := fork0 389 10 14 59049 54674 (by decide) f430 f433
private theorem f435 : scan 389 12 12 19683 16766 = true := fork0 389 11 12 19683 16766 (by decide) f429 f434
private theorem f436 : scan 389 13 10 6561 4616 = true := fork0 389 12 10 6561 4616 (by decide) f426 f435
private theorem f437 : scan 389 14 8 2187 890 = true := fork0 389 13 8 2187 890 (by decide) f421 f436
private theorem f438 : scan 389 15 6 729 593 = true := fork1 389 14 6 729 593 (by decide) f414 f437
private theorem f439 : scan 389 16 4 243 152 = true := fork0 389 15 4 243 152 (by decide) f405 f438
private theorem f440 : scan 389 17 2 81 20 = true := fork0 389 16 2 81 20 (by decide) f394 f439
private theorem f441 : scan 389 14 0 243 205 = true := by decide +kernel
private theorem f442 : scan 389 13 0 729 490 = true := by decide +kernel
private theorem f443 : scan 389 12 2 2187 1282 = true := by decide +kernel
private theorem f444 : scan 389 11 4 6561 283 = true := by decide +kernel
private theorem f445 : scan 389 10 6 19683 15187 = true := by decide +kernel
private theorem f446 : scan 389 10 11 59049 16037 = true := by decide +kernel
private theorem f447 : scan 389 11 9 19683 10691 = true := fork1 389 10 9 19683 10691 (by decide) f445 f446
private theorem f448 : scan 389 12 7 6561 566 = true := fork0 389 11 7 6561 566 (by decide) f444 f447
private theorem f449 : scan 389 13 5 2187 377 = true := fork1 389 12 5 2187 377 (by decide) f443 f448
private theorem f450 : scan 389 14 3 729 251 = true := fork1 389 13 3 729 251 (by decide) f442 f449
private theorem f451 : scan 389 15 1 243 167 = true := fork1 389 14 1 243 167 (by decide) f441 f450
private theorem f452 : scan 389 13 0 729 581 = true := by decide +kernel
private theorem f453 : scan 389 12 2 2187 325 = true := by decide +kernel
private theorem f454 : scan 389 11 4 6561 2128 = true := by decide +kernel
private theorem f455 : scan 389 10 6 19683 8113 = true := by decide +kernel
private theorem f456 : scan 389 10 11 59049 53864 = true := by decide +kernel
private theorem f457 : scan 389 11 9 19683 16226 = true := fork0 389 10 9 19683 16226 (by decide) f455 f456
private theorem f458 : scan 389 12 7 6561 4256 = true := fork0 389 11 7 6561 4256 (by decide) f454 f457
private theorem f459 : scan 389 13 5 2187 650 = true := fork0 389 12 5 2187 650 (by decide) f453 f458
private theorem f460 : scan 389 14 3 729 433 = true := fork1 389 13 3 729 433 (by decide) f452 f459
private theorem f461 : scan 389 12 2 2187 1145 = true := by decide +kernel
private theorem f462 : scan 389 11 4 6561 3358 = true := by decide +kernel
private theorem f463 : scan 389 10 6 19683 9958 = true := by decide +kernel
private theorem f464 : scan 389 10 11 59049 350 = true := by decide +kernel
private theorem f465 : scan 389 11 9 19683 233 = true := fork1 389 10 9 19683 233 (by decide) f463 f464
private theorem f466 : scan 389 12 7 6561 155 = true := fork1 389 11 7 6561 155 (by decide) f462 f465
private theorem f467 : scan 389 13 5 2187 103 = true := fork1 389 12 5 2187 103 (by decide) f461 f466
private theorem f468 : scan 389 11 4 6561 4178 = true := by decide +kernel
private theorem f469 : scan 389 10 6 19683 11188 = true := by decide +kernel
private theorem f470 : scan 389 10 11 59049 4040 = true := by decide +kernel
private theorem f471 : scan 389 11 9 19683 2693 = true := fork1 389 10 9 19683 2693 (by decide) f469 f470
private theorem f472 : scan 389 12 7 6561 1795 = true := fork1 389 11 7 6561 1795 (by decide) f468 f471
private theorem f473 : scan 389 10 6 19683 18569 = true := by decide +kernel
private theorem f474 : scan 389 10 11 59049 26183 = true := by decide +kernel
private theorem f475 : scan 389 11 9 19683 17455 = true := fork1 389 10 9 19683 17455 (by decide) f473 f474
private theorem f476 : scan 389 10 11 59049 40945 = true := by decide +kernel
private theorem f477 : scan 389 9 13 177147 17131 = true := by decide +kernel
private theorem f478 : scan 389 9 18 531441 317114 = true := by decide +kernel
private theorem f479 : scan 389 10 16 177147 34262 = true := fork0 389 9 16 177147 34262 (by decide) f477 f478
private theorem f480 : scan 389 11 14 59049 22841 = true := fork1 389 10 14 59049 22841 (by decide) f476 f479
private theorem f481 : scan 389 12 12 19683 15227 = true := fork1 389 11 12 19683 15227 (by decide) f475 f480
private theorem f482 : scan 389 13 10 6561 3590 = true := fork0 389 12 10 6561 3590 (by decide) f472 f481
private theorem f483 : scan 389 14 8 2187 206 = true := fork0 389 13 8 2187 206 (by decide) f467 f482
private theorem f484 : scan 389 15 6 729 137 = true := fork1 389 14 6 729 137 (by decide) f460 f483
private theorem f485 : scan 389 16 4 243 91 = true := fork1 389 15 4 243 91 (by decide) f451 f484
private theorem f486 : scan 389 13 0 729 262 = true := by decide +kernel
private theorem f487 : scan 389 12 2 2187 940 = true := by decide +kernel
private theorem f488 : scan 389 11 4 6561 6331 = true := by decide +kernel
private theorem f489 : scan 389 10 6 19683 4576 = true := by decide +kernel
private theorem f490 : scan 389 10 11 59049 43253 = true := by decide +kernel
private theorem f491 : scan 389 11 9 19683 9152 = true := fork0 389 10 9 19683 9152 (by decide) f489 f490
private theorem f492 : scan 389 12 7 6561 6101 = true := fork1 389 11 7 6561 6101 (by decide) f488 f491
private theorem f493 : scan 389 13 5 2187 1880 = true := fork0 389 12 5 2187 1880 (by decide) f487 f492
private theorem f494 : scan 389 14 3 729 524 = true := fork0 389 13 3 729 524 (by decide) f486 f493
private theorem f495 : scan 389 12 2 2187 1760 = true := by decide +kernel
private theorem f496 : scan 389 11 4 6561 1000 = true := by decide +kernel
private theorem f497 : scan 389 10 6 19683 6421 = true := by decide +kernel
private theorem f498 : scan 389 10 11 59049 48788 = true := by decide +kernel
private theorem f499 : scan 389 11 9 19683 12842 = true := fork0 389 10 9 19683 12842 (by decide) f497 f498
private theorem f500 : scan 389 12 7 6561 2000 = true := fork0 389 11 7 6561 2000 (by decide) f496 f499
private theorem f501 : scan 389 13 5 2187 1333 = true := fork1 389 12 5 2187 1333 (by decide) f495 f500
private theorem f502 : scan 389 11 4 6561 1820 = true := by decide +kernel
private theorem f503 : scan 389 10 6 19683 7651 = true := by decide +kernel
private theorem f504 : scan 389 10 11 59049 52478 = true := by decide +kernel
private theorem f505 : scan 389 11 9 19683 15302 = true := fork0 389 10 9 19683 15302 (by decide) f503 f504
private theorem f506 : scan 389 12 7 6561 3640 = true := fork0 389 11 7 6561 3640 (by decide) f502 f505
private theorem f507 : scan 389 10 6 19683 15032 = true := by decide +kernel
private theorem f508 : scan 389 10 11 59049 15572 = true := by decide +kernel
private theorem f509 : scan 389 11 9 19683 10381 = true := fork1 389 10 9 19683 10381 (by decide) f507 f508
private theorem f510 : scan 389 10 11 59049 30334 = true := by decide +kernel
private theorem f511 : scan 389 9 13 177147 89788 = true := by decide +kernel
private theorem f512 : scan 389 9 18 531441 3644 = true := by decide +kernel
private theorem f513 : scan 389 10 16 177147 2429 = true := fork1 389 9 16 177147 2429 (by decide) f511 f512
private theorem f514 : scan 389 11 14 59049 1619 = true := fork1 389 10 14 59049 1619 (by decide) f510 f513
private theorem f515 : scan 389 12 12 19683 1079 = true := fork1 389 11 12 19683 1079 (by decide) f509 f514
private theorem f516 : scan 389 13 10 6561 719 = true := fork1 389 12 10 6561 719 (by decide) f506 f515
private theorem f517 : scan 389 14 8 2187 479 = true := fork1 389 13 8 2187 479 (by decide) f501 f516
private theorem f518 : scan 389 15 6 729 319 = true := fork1 389 14 6 729 319 (by decide) f494 f517
private theorem f519 : scan 389 12 2 2187 2170 = true := by decide +kernel
private theorem f520 : scan 389 11 4 6561 1615 = true := by decide +kernel
private theorem f521 : scan 389 10 6 19683 17185 = true := by decide +kernel
private theorem f522 : scan 389 10 11 59049 22031 = true := by decide +kernel
private theorem f523 : scan 389 11 9 19683 14687 = true := fork1 389 10 9 19683 14687 (by decide) f521 f522
private theorem f524 : scan 389 12 7 6561 3230 = true := fork0 389 11 7 6561 3230 (by decide) f520 f523
private theorem f525 : scan 389 13 5 2187 2153 = true := fork1 389 12 5 2187 2153 (by decide) f519 f524
private theorem f526 : scan 389 11 4 6561 2435 = true := by decide +kernel
private theorem f527 : scan 389 10 6 19683 18415 = true := by decide +kernel
private theorem f528 : scan 389 10 11 59049 25721 = true := by decide +kernel
private theorem f529 : scan 389 11 9 19683 17147 = true := fork1 389 10 9 19683 17147 (by decide) f527 f528
private theorem f530 : scan 389 12 7 6561 4870 = true := fork0 389 11 7 6561 4870 (by decide) f526 f529
private theorem f531 : scan 389 10 6 19683 6113 = true := by decide +kernel
private theorem f532 : scan 389 10 11 59049 47864 = true := by decide +kernel
private theorem f533 : scan 389 11 9 19683 12226 = true := fork0 389 10 9 19683 12226 (by decide) f531 f532
private theorem f534 : scan 389 10 11 59049 3577 = true := by decide +kernel
private theorem f535 : scan 389 9 13 177147 138226 = true := by decide +kernel
private theorem f536 : scan 389 9 18 531441 148958 = true := by decide +kernel
private theorem f537 : scan 389 10 16 177147 99305 = true := fork1 389 9 16 177147 99305 (by decide) f535 f536
private theorem f538 : scan 389 11 14 59049 7154 = true := fork0 389 10 14 59049 7154 (by decide) f534 f537
private theorem f539 : scan 389 12 12 19683 4769 = true := fork1 389 11 12 19683 4769 (by decide) f533 f538
private theorem f540 : scan 389 13 10 6561 3179 = true := fork1 389 12 10 6561 3179 (by decide) f530 f539
private theorem f541 : scan 389 14 8 2187 2119 = true := fork1 389 13 8 2187 2119 (by decide) f525 f540
private theorem f542 : scan 389 11 4 6561 2845 = true := by decide +kernel
private theorem f543 : scan 389 10 6 19683 19030 = true := by decide +kernel
private theorem f544 : scan 389 10 11 59049 27566 = true := by decide +kernel
private theorem f545 : scan 389 11 9 19683 18377 = true := fork1 389 10 9 19683 18377 (by decide) f543 f544
private theorem f546 : scan 389 12 7 6561 5690 = true := fork0 389 11 7 6561 5690 (by decide) f542 f545
private theorem f547 : scan 389 10 6 19683 6728 = true := by decide +kernel
private theorem f548 : scan 389 10 11 59049 49709 = true := by decide +kernel
private theorem f549 : scan 389 11 9 19683 13456 = true := fork0 389 10 9 19683 13456 (by decide) f547 f548
private theorem f550 : scan 389 10 11 59049 5422 = true := by decide +kernel
private theorem f551 : scan 389 9 13 177147 52420 = true := by decide +kernel
private theorem f552 : scan 389 9 18 531441 422981 = true := by decide +kernel
private theorem f553 : scan 389 10 16 177147 104840 = true := fork0 389 9 16 177147 104840 (by decide) f551 f552
private theorem f554 : scan 389 11 14 59049 10844 = true := fork0 389 10 14 59049 10844 (by decide) f550 f553
private theorem f555 : scan 389 12 12 19683 7229 = true := fork1 389 11 12 19683 7229 (by decide) f549 f554
private theorem f556 : scan 389 13 10 6561 4819 = true := fork1 389 12 10 6561 4819 (by decide) f546 f555
private theorem f557 : scan 389 10 6 19683 577 = true := by decide +kernel
private theorem f558 : scan 389 10 11 59049 31256 = true := by decide +kernel
private theorem f559 : scan 389 11 9 19683 1154 = true := fork0 389 10 9 19683 1154 (by decide) f557 f558
private theorem f560 : scan 389 10 11 59049 46018 = true := by decide +kernel
private theorem f561 : scan 389 9 13 177147 113314 = true := by decide +kernel
private theorem f562 : scan 389 9 18 531441 74222 = true := by decide +kernel
private theorem f563 : scan 389 10 16 177147 49481 = true := fork1 389 9 16 177147 49481 (by decide) f561 f562
private theorem f564 : scan 389 11 14 59049 32987 = true := fork1 389 10 14 59049 32987 (by decide) f560 f563
private theorem f565 : scan 389 12 12 19683 2308 = true := fork0 389 11 12 19683 2308 (by decide) f559 f564
private theorem f566 : scan 389 10 11 59049 53399 = true := by decide +kernel
private theorem f567 : scan 389 9 13 177147 35812 = true := by decide +kernel
private theorem f568 : scan 389 9 18 531441 373157 = true := by decide +kernel
private theorem f569 : scan 389 10 16 177147 71624 = true := fork0 389 9 16 177147 71624 (by decide) f567 f568
private theorem f570 : scan 389 11 14 59049 47749 = true := fork1 389 10 14 59049 47749 (by decide) f566 f569
private theorem f571 : scan 389 9 13 177147 102242 = true := by decide +kernel
private theorem f572 : scan 389 9 18 531441 41006 = true := by decide +kernel
private theorem f573 : scan 389 10 16 177147 27337 = true := fork1 389 9 16 177147 27337 (by decide) f571 f572
private theorem f574 : scan 389 9 18 531441 173866 = true := by decide +kernel
private theorem f575 : scan 389 8 20 1594323 659380 = true := by decide +kernel
private theorem f576 : scan 389 8 25 4782969 4369625 = true := by decide +kernel
private theorem f577 : scan 389 9 23 1594323 1318760 = true := fork0 389 8 23 1594323 1318760 (by decide) f575 f576
private theorem f578 : scan 389 10 21 531441 347732 = true := fork0 389 9 21 531441 347732 (by decide) f574 f577
private theorem f579 : scan 389 11 19 177147 54674 = true := fork0 389 10 19 177147 54674 (by decide) f573 f578
private theorem f580 : scan 389 12 17 59049 36449 = true := fork1 389 11 17 59049 36449 (by decide) f570 f579
private theorem f581 : scan 389 13 15 19683 4616 = true := fork0 389 12 15 19683 4616 (by decide) f565 f580
private theorem f582 : scan 389 14 13 6561 3077 = true := fork1 389 13 13 6561 3077 (by decide) f556 f581
private theorem f583 : scan 389 15 11 2187 2051 = true := fork1 389 14 11 2187 2051 (by decide) f541 f582
private theorem f584 : scan 389 16 9 729 638 = true := fork0 389 15 9 729 638 (by decide) f518 f583
private theorem f585 : scan 389 17 7 243 182 = true := fork0 389 16 7 243 182 (by decide) f485 f584
private theorem f586 : scan 389 18 5 81 40 = true := fork0 389 17 5 81 40 (by decide) f440 f585
private theorem f587 : scan 389 14 0 243 167 = true := by decide +kernel
private theorem f588 : scan 389 13 0 729 433 = true := by decide +kernel
private theorem f589 : scan 389 12 2 2187 103 = true := by decide +kernel
private theorem f590 : scan 389 11 4 6561 1795 = true := by decide +kernel
private theorem f591 : scan 389 10 6 19683 17455 = true := by decide +kernel
private theorem f592 : scan 389 10 11 59049 22841 = true := by decide +kernel
private theorem f593 : scan 389 11 9 19683 15227 = true := fork1 389 10 9 19683 15227 (by decide) f591 f592
private theorem f594 : scan 389 12 7 6561 3590 = true := fork0 389 11 7 6561 3590 (by decide) f590 f593
private theorem f595 : scan 389 13 5 2187 206 = true := fork0 389 12 5 2187 206 (by decide) f589 f594
private theorem f596 : scan 389 14 3 729 137 = true := fork1 389 13 3 729 137 (by decide) f588 f595
private theorem f597 : scan 389 15 1 243 91 = true := fork1 389 14 1 243 91 (by decide) f587 f596
private theorem f598 : scan 389 13 0 729 524 = true := by decide +kernel
private theorem f599 : scan 389 12 2 2187 1333 = true := by decide +kernel
private theorem f600 : scan 389 11 4 6561 3640 = true := by decide +kernel
private theorem f601 : scan 389 10 6 19683 10381 = true := by decide +kernel
private theorem f602 : scan 389 10 11 59049 1619 = true := by decide +kernel
private theorem f603 : scan 389 11 9 19683 1079 = true := fork1 389 10 9 19683 1079 (by decide) f601 f602
private theorem f604 : scan 389 12 7 6561 719 = true := fork1 389 11 7 6561 719 (by decide) f600 f603
private theorem f605 : scan 389 13 5 2187 479 = true := fork1 389 12 5 2187 479 (by decide) f599 f604
private theorem f606 : scan 389 14 3 729 319 = true := fork1 389 13 3 729 319 (by decide) f598 f605
private theorem f607 : scan 389 12 2 2187 2153 = true := by decide +kernel
private theorem f608 : scan 389 11 4 6561 4870 = true := by decide +kernel
private theorem f609 : scan 389 10 6 19683 12226 = true := by decide +kernel
private theorem f610 : scan 389 10 11 59049 7154 = true := by decide +kernel
private theorem f611 : scan 389 11 9 19683 4769 = true := fork1 389 10 9 19683 4769 (by decide) f609 f610
private theorem f612 : scan 389 12 7 6561 3179 = true := fork1 389 11 7 6561 3179 (by decide) f608 f611
private theorem f613 : scan 389 13 5 2187 2119 = true := fork1 389 12 5 2187 2119 (by decide) f607 f612
private theorem f614 : scan 389 11 4 6561 5690 = true := by decide +kernel
private theorem f615 : scan 389 10 6 19683 13456 = true := by decide +kernel
private theorem f616 : scan 389 10 11 59049 10844 = true := by decide +kernel
private theorem f617 : scan 389 11 9 19683 7229 = true := fork1 389 10 9 19683 7229 (by decide) f615 f616
private theorem f618 : scan 389 12 7 6561 4819 = true := fork1 389 11 7 6561 4819 (by decide) f614 f617
private theorem f619 : scan 389 10 6 19683 1154 = true := by decide +kernel
private theorem f620 : scan 389 10 11 59049 32987 = true := by decide +kernel
private theorem f621 : scan 389 11 9 19683 2308 = true := fork0 389 10 9 19683 2308 (by decide) f619 f620
private theorem f622 : scan 389 10 11 59049 47749 = true := by decide +kernel
private theorem f623 : scan 389 9 13 177147 27337 = true := by decide +kernel
private theorem f624 : scan 389 9 18 531441 347732 = true := by decide +kernel
private theorem f625 : scan 389 10 16 177147 54674 = true := fork0 389 9 16 177147 54674 (by decide) f623 f624
private theorem f626 : scan 389 11 14 59049 36449 = true := fork1 389 10 14 59049 36449 (by decide) f622 f625
private theorem f627 : scan 389 12 12 19683 4616 = true := fork0 389 11 12 19683 4616 (by decide) f621 f626
private theorem f628 : scan 389 13 10 6561 3077 = true := fork1 389 12 10 6561 3077 (by decide) f618 f627
private theorem f629 : scan 389 14 8 2187 2051 = true := fork1 389 13 8 2187 2051 (by decide) f613 f628
private theorem f630 : scan 389 15 6 729 638 = true := fork0 389 14 6 729 638 (by decide) f606 f629
private theorem f631 : scan 389 16 4 243 182 = true := fork0 389 15 4 243 182 (by decide) f597 f630
private theorem f632 : scan 389 13 0 729 205 = true := by decide +kernel
private theorem f633 : scan 389 12 2 2187 1948 = true := by decide +kernel
private theorem f634 : scan 389 11 4 6561 1282 = true := by decide +kernel
private theorem f635 : scan 389 10 6 19683 6844 = true := by decide +kernel
private theorem f636 : scan 389 10 11 59049 50057 = true := by decide +kernel
private theorem f637 : scan 389 11 9 19683 13688 = true := fork0 389 10 9 19683 13688 (by decide) f635 f636
private theorem f638 : scan 389 12 7 6561 2564 = true := fork0 389 11 7 6561 2564 (by decide) f634 f637
private theorem f639 : scan 389 13 5 2187 1709 = true := fork1 389 12 5 2187 1709 (by decide) f633 f638
private theorem f640 : scan 389 14 3 729 410 = true := fork0 389 13 3 729 410 (by decide) f632 f639
private theorem f641 : scan 389 12 2 2187 581 = true := by decide +kernel
private theorem f642 : scan 389 11 4 6561 2512 = true := by decide +kernel
private theorem f643 : scan 389 10 6 19683 8689 = true := by decide +kernel
private theorem f644 : scan 389 10 11 59049 55592 = true := by decide +kernel
private theorem f645 : scan 389 11 9 19683 17378 = true := fork0 389 10 9 19683 17378 (by decide) f643 f644
private theorem f646 : scan 389 12 7 6561 5024 = true := fork0 389 11 7 6561 5024 (by decide) f642 f645
private theorem f647 : scan 389 13 5 2187 1162 = true := fork0 389 12 5 2187 1162 (by decide) f641 f646
private theorem f648 : scan 389 11 4 6561 3332 = true := by decide +kernel
private theorem f649 : scan 389 10 6 19683 9919 = true := by decide +kernel
private theorem f650 : scan 389 10 11 59049 233 = true := by decide +kernel
private theorem f651 : scan 389 11 9 19683 155 = true := fork1 389 10 9 19683 155 (by decide) f649 f650
private theorem f652 : scan 389 12 7 6561 103 = true := fork1 389 11 7 6561 103 (by decide) f648 f651
private theorem f653 : scan 389 10 6 19683 17300 = true := by decide +kernel
private theorem f654 : scan 389 10 11 59049 22376 = true := by decide +kernel
private theorem f655 : scan 389 11 9 19683 14917 = true := fork1 389 10 9 19683 14917 (by decide) f653 f654
private theorem f656 : scan 389 10 11 59049 37138 = true := by decide +kernel
private theorem f657 : scan 389 9 13 177147 99994 = true := by decide +kernel
private theorem f658 : scan 389 9 18 531441 34262 = true := by decide +kernel
private theorem f659 : scan 389 10 16 177147 22841 = true := fork1 389 9 16 177147 22841 (by decide) f657 f658
private theorem f660 : scan 389 11 14 59049 15227 = true := fork1 389 10 14 59049 15227 (by decide) f656 f659
private theorem f661 : scan 389 12 12 19683 10151 = true := fork1 389 11 12 19683 10151 (by decide) f655 f660
private theorem f662 : scan 389 13 10 6561 206 = true := fork0 389 12 10 6561 206 (by decide) f652 f661
private theorem f663 : scan 389 14 8 2187 137 = true := fork1 389 13 8 2187 137 (by decide) f647 f662
private theorem f664 : scan 389 15 6 729 91 = true := fork1 389 14 6 729 91 (by decide) f640 f663
private theorem f665 : scan 389 12 2 2187 991 = true := by decide +kernel
private theorem f666 : scan 389 11 4 6561 3127 = true := by decide +kernel
private theorem f667 : scan 389 10 6 19683 19453 = true := by decide +kernel
private theorem f668 : scan 389 10 11 59049 28835 = true := by decide +kernel
private theorem f669 : scan 389 11 9 19683 19223 = true := fork1 389 10 9 19683 19223 (by decide) f667 f668
private theorem f670 : scan 389 12 7 6561 6254 = true := fork0 389 11 7 6561 6254 (by decide) f666 f669
private theorem f671 : scan 389 13 5 2187 1982 = true := fork0 389 12 5 2187 1982 (by decide) f665 f670
private theorem f672 : scan 389 11 4 6561 3947 = true := by decide +kernel
private theorem f673 : scan 389 10 6 19683 1000 = true := by decide +kernel
private theorem f674 : scan 389 10 11 59049 32525 = true := by decide +kernel
private theorem f675 : scan 389 11 9 19683 2000 = true := fork0 389 10 9 19683 2000 (by decide) f673 f674
private theorem f676 : scan 389 12 7 6561 1333 = true := fork1 389 11 7 6561 1333 (by decide) f672 f675
private theorem f677 : scan 389 10 6 19683 8381 = true := by decide +kernel
private theorem f678 : scan 389 10 11 59049 54668 = true := by decide +kernel
private theorem f679 : scan 389 11 9 19683 16762 = true := fork0 389 10 9 19683 16762 (by decide) f677 f678
private theorem f680 : scan 389 10 11 59049 10381 = true := by decide +kernel
private theorem f681 : scan 389 9 13 177147 148432 = true := by decide +kernel
private theorem f682 : scan 389 9 18 531441 179576 = true := by decide +kernel
private theorem f683 : scan 389 10 16 177147 119717 = true := fork1 389 9 16 177147 119717 (by decide) f681 f682
private theorem f684 : scan 389 11 14 59049 20762 = true := fork0 389 10 14 59049 20762 (by decide) f680 f683
private theorem f685 : scan 389 12 12 19683 13841 = true := fork1 389 11 12 19683 13841 (by decide) f679 f684
private theorem f686 : scan 389 13 10 6561 2666 = true := fork0 389 12 10 6561 2666 (by decide) f676 f685
private theorem f687 : scan 389 14 8 2187 1777 = true := fork1 389 13 8 2187 1777 (by decide) f671 f686
private theorem f688 : scan 389 11 4 6561 4357 = true := by decide +kernel
private theorem f689 : scan 389 10 6 19683 1615 = true := by decide +kernel
private theorem f690 : scan 389 10 11 59049 34370 = true := by decide +kernel
private theorem f691 : scan 389 11 9 19683 3230 = true := fork0 389 10 9 19683 3230 (by decide) f689 f690
private theorem f692 : scan 389 12 7 6561 2153 = true := fork1 389 11 7 6561 2153 (by decide) f688 f691
private theorem f693 : scan 389 10 6 19683 8996 = true := by decide +kernel
private theorem f694 : scan 389 10 11 59049 56513 = true := by decide +kernel
private theorem f695 : scan 389 11 9 19683 17992 = true := fork0 389 10 9 19683 17992 (by decide) f693 f694
private theorem f696 : scan 389 10 11 59049 12226 = true := by decide +kernel
private theorem f697 : scan 389 9 13 177147 62626 = true := by decide +kernel
private theorem f698 : scan 389 9 18 531441 453599 = true := by decide +kernel
private theorem f699 : scan 389 10 16 177147 125252 = true := fork0 389 9 16 177147 125252 (by decide) f697 f698
private theorem f700 : scan 389 11 14 59049 24452 = true := fork0 389 10 14 59049 24452 (by decide) f696 f699
private theorem f701 : scan 389 12 12 19683 16301 = true := fork1 389 11 12 19683 16301 (by decide) f695 f700
private theorem f702 : scan 389 13 10 6561 4306 = true := fork0 389 12 10 6561 4306 (by decide) f692 f701
private theorem f703 : scan 389 10 6 19683 2845 = true := by decide +kernel
private theorem f704 : scan 389 10 11 59049 38060 = true := by decide +kernel
private theorem f705 : scan 389 11 9 19683 5690 = true := fork0 389 10 9 19683 5690 (by decide) f703 f704
private theorem f706 : scan 389 10 11 59049 52822 = true := by decide +kernel
private theorem f707 : scan 389 9 13 177147 123520 = true := by decide +kernel
private theorem f708 : scan 389 9 18 531441 104840 = true := by decide +kernel
private theorem f709 : scan 389 10 16 177147 69893 = true := fork1 389 9 16 177147 69893 (by decide) f707 f708
private theorem f710 : scan 389 11 14 59049 46595 = true := fork1 389 10 14 59049 46595 (by decide) f706 f709
private theorem f711 : scan 389 12 12 19683 11380 = true := fork0 389 11 12 19683 11380 (by decide) f705 f710
private theorem f712 : scan 389 10 11 59049 1154 = true := by decide +kernel
private theorem f713 : scan 389 9 13 177147 46018 = true := by decide +kernel
private theorem f714 : scan 389 9 18 531441 403775 = true := by decide +kernel
private theorem f715 : scan 389 10 16 177147 92036 = true := fork0 389 9 16 177147 92036 (by decide) f713 f714
private theorem f716 : scan 389 11 14 59049 2308 = true := fork0 389 10 14 59049 2308 (by decide) f712 f715
private theorem f717 : scan 389 9 13 177147 112448 = true := by decide +kernel
private theorem f718 : scan 389 9 18 531441 71624 = true := by decide +kernel
private theorem f719 : scan 389 10 16 177147 47749 = true := fork1 389 9 16 177147 47749 (by decide) f717 f718
private theorem f720 : scan 389 9 18 531441 204484 = true := by decide +kernel
private theorem f721 : scan 389 8 20 1594323 705307 = true := by decide +kernel
private theorem f722 : scan 389 8 25 4782969 4507406 = true := by decide +kernel
private theorem f723 : scan 389 9 23 1594323 1410614 = true := fork0 389 8 23 1594323 1410614 (by decide) f721 f722
private theorem f724 : scan 389 10 21 531441 408968 = true := fork0 389 9 21 531441 408968 (by decide) f720 f723
private theorem f725 : scan 389 11 19 177147 95498 = true := fork0 389 10 19 177147 95498 (by decide) f719 f724
private theorem f726 : scan 389 12 17 59049 4616 = true := fork0 389 11 17 59049 4616 (by decide) f716 f725
private theorem f727 : scan 389 13 15 19683 3077 = true := fork1 389 12 15 19683 3077 (by decide) f711 f726
private theorem f728 : scan 389 14 13 6561 2051 = true := fork1 389 13 13 6561 2051 (by decide) f702 f727
private theorem f729 : scan 389 15 11 2187 1367 = true := fork1 389 14 11 2187 1367 (by decide) f687 f728
private theorem f730 : scan 389 16 9 729 182 = true := fork0 389 15 9 729 182 (by decide) f664 f729
private theorem f731 : scan 389 17 7 243 121 = true := fork1 389 16 7 243 121 (by decide) f631 f730
private theorem f732 : scan 389 13 0 729 410 = true := by decide +kernel
private theorem f733 : scan 389 12 2 2187 1162 = true := by decide +kernel
private theorem f734 : scan 389 11 4 6561 103 = true := by decide +kernel
private theorem f735 : scan 389 10 6 19683 14917 = true := by decide +kernel
private theorem f736 : scan 389 10 11 59049 15227 = true := by decide +kernel
private theorem f737 : scan 389 11 9 19683 10151 = true := fork1 389 10 9 19683 10151 (by decide) f735 f736
private theorem f738 : scan 389 12 7 6561 206 = true := fork0 389 11 7 6561 206 (by decide) f734 f737
private theorem f739 : scan 389 13 5 2187 137 = true := fork1 389 12 5 2187 137 (by decide) f733 f738
private theorem f740 : scan 389 14 3 729 91 = true := fork1 389 13 3 729 91 (by decide) f732 f739
private theorem f741 : scan 389 12 2 2187 1982 = true := by decide +kernel
private theorem f742 : scan 389 11 4 6561 1333 = true := by decide +kernel
private theorem f743 : scan 389 10 6 19683 16762 = true := by decide +kernel
private theorem f744 : scan 389 10 11 59049 20762 = true := by decide +kernel
private theorem f745 : scan 389 11 9 19683 13841 = true := fork1 389 10 9 19683 13841 (by decide) f743 f744
private theorem f746 : scan 389 12 7 6561 2666 = true := fork0 389 11 7 6561 2666 (by decide) f742 f745
private theorem f747 : scan 389 13 5 2187 1777 = true := fork1 389 12 5 2187 1777 (by decide) f741 f746
private theorem f748 : scan 389 11 4 6561 2153 = true := by decide +kernel
private theorem f749 : scan 389 10 6 19683 17992 = true := by decide +kernel
private theorem f750 : scan 389 10 11 59049 24452 = true := by decide +kernel
private theorem f751 : scan 389 11 9 19683 16301 = true := fork1 389 10 9 19683 16301 (by decide) f749 f750
private theorem f752 : scan 389 12 7 6561 4306 = true := fork0 389 11 7 6561 4306 (by decide) f748 f751
private theorem f753 : scan 389 10 6 19683 5690 = true := by decide +kernel
private theorem f754 : scan 389 10 11 59049 46595 = true := by decide +kernel
private theorem f755 : scan 389 11 9 19683 11380 = true := fork0 389 10 9 19683 11380 (by decide) f753 f754
private theorem f756 : scan 389 10 11 59049 2308 = true := by decide +kernel
private theorem f757 : scan 389 9 13 177147 47749 = true := by decide +kernel
private theorem f758 : scan 389 9 18 531441 408968 = true := by decide +kernel
private theorem f759 : scan 389 10 16 177147 95498 = true := fork0 389 9 16 177147 95498 (by decide) f757 f758
private theorem f760 : scan 389 11 14 59049 4616 = true := fork0 389 10 14 59049 4616 (by decide) f756 f759
private theorem f761 : scan 389 12 12 19683 3077 = true := fork1 389 11 12 19683 3077 (by decide) f755 f760
private theorem f762 : scan 389 13 10 6561 2051 = true := fork1 389 12 10 6561 2051 (by decide) f752 f761
private theorem f763 : scan 389 14 8 2187 1367 = true := fork1 389 13 8 2187 1367 (by decide) f747 f762
private theorem f764 : scan 389 15 6 729 182 = true := fork0 389 14 6 729 182 (by decide) f740 f763
private theorem f765 : scan 389 12 2 2187 205 = true := by decide +kernel
private theorem f766 : scan 389 11 4 6561 1948 = true := by decide +kernel
private theorem f767 : scan 389 10 6 19683 7843 = true := by decide +kernel
private theorem f768 : scan 389 10 11 59049 53054 = true := by decide +kernel
private theorem f769 : scan 389 11 9 19683 15686 = true := fork0 389 10 9 19683 15686 (by decide) f767 f768
private theorem f770 : scan 389 12 7 6561 3896 = true := fork0 389 11 7 6561 3896 (by decide) f766 f769
private theorem f771 : scan 389 13 5 2187 410 = true := fork0 389 12 5 2187 410 (by decide) f765 f770
private theorem f772 : scan 389 11 4 6561 2768 = true := by decide +kernel
private theorem f773 : scan 389 10 6 19683 9073 = true := by decide +kernel
private theorem f774 : scan 389 10 11 59049 56744 = true := by decide +kernel
private theorem f775 : scan 389 11 9 19683 18146 = true := fork0 389 10 9 19683 18146 (by decide) f773 f774
private theorem f776 : scan 389 12 7 6561 5536 = true := fork0 389 11 7 6561 5536 (by decide) f772 f775
private theorem f777 : scan 389 10 6 19683 16454 = true := by decide +kernel
private theorem f778 : scan 389 10 11 59049 19838 = true := by decide +kernel
private theorem f779 : scan 389 11 9 19683 13225 = true := fork1 389 10 9 19683 13225 (by decide) f777 f778
private theorem f780 : scan 389 10 11 59049 34600 = true := by decide +kernel
private theorem f781 : scan 389 9 13 177147 96187 = true := by decide +kernel
private theorem f782 : scan 389 9 18 531441 22841 = true := by decide +kernel
private theorem f783 : scan 389 10 16 177147 15227 = true := fork1 389 9 16 177147 15227 (by decide) f781 f782
private theorem f784 : scan 389 11 14 59049 10151 = true := fork1 389 10 14 59049 10151 (by decide) f780 f783
private theorem f785 : scan 389 12 12 19683 6767 = true := fork1 389 11 12 19683 6767 (by decide) f779 f784
private theorem f786 : scan 389 13 10 6561 4511 = true := fork1 389 12 10 6561 4511 (by decide) f776 f785
private theorem f787 : scan 389 14 8 2187 820 = true := fork0 389 13 8 2187 820 (by decide) f771 f786
private theorem f788 : scan 389 11 4 6561 3178 = true := by decide +kernel
private theorem f789 : scan 389 10 6 19683 9688 = true := by decide +kernel
private theorem f790 : scan 389 10 11 59049 58589 = true := by decide +kernel
private theorem f791 : scan 389 11 9 19683 19376 = true := fork0 389 10 9 19683 19376 (by decide) f789 f790
private theorem f792 : scan 389 12 7 6561 6356 = true := fork0 389 11 7 6561 6356 (by decide) f788 f791
private theorem f793 : scan 389 10 6 19683 17069 = true := by decide +kernel
private theorem f794 : scan 389 10 11 59049 21683 = true := by decide +kernel
private theorem f795 : scan 389 11 9 19683 14455 = true := fork1 389 10 9 19683 14455 (by decide) f793 f794
private theorem f796 : scan 389 10 11 59049 36445 = true := by decide +kernel
private theorem f797 : scan 389 9 13 177147 10381 = true := by decide +kernel
private theorem f798 : scan 389 9 18 531441 296864 = true := by decide +kernel
private theorem f799 : scan 389 10 16 177147 20762 = true := fork0 389 9 16 177147 20762 (by decide) f797 f798
private theorem f800 : scan 389 11 14 59049 13841 = true := fork1 389 10 14 59049 13841 (by decide) f796 f799
private theorem f801 : scan 389 12 12 19683 9227 = true := fork1 389 11 12 19683 9227 (by decide) f795 f800
private theorem f802 : scan 389 13 10 6561 6151 = true := fork1 389 12 10 6561 6151 (by decide) f792 f801
private theorem f803 : scan 389 10 6 19683 10918 = true := by decide +kernel
private theorem f804 : scan 389 10 11 59049 3230 = true := by decide +kernel
private theorem f805 : scan 389 11 9 19683 2153 = true := fork1 389 10 9 19683 2153 (by decide) f803 f804
private theorem f806 : scan 389 10 11 59049 17992 = true := by decide +kernel
private theorem f807 : scan 389 9 13 177147 71275 = true := by decide +kernel
private theorem f808 : scan 389 9 18 531441 479546 = true := by decide +kernel
private theorem f809 : scan 389 10 16 177147 142550 = true := fork0 389 9 16 177147 142550 (by decide) f807 f808
private theorem f810 : scan 389 11 14 59049 35984 = true := fork0 389 10 14 59049 35984 (by decide) f806 f809
private theorem f811 : scan 389 12 12 19683 4306 = true := fork0 389 11 12 19683 4306 (by decide) f805 f810
private theorem f812 : scan 389 10 11 59049 25373 = true := by decide +kernel
private theorem f813 : scan 389 9 13 177147 170920 = true := by decide +kernel
private theorem f814 : scan 389 9 18 531441 247040 = true := by decide +kernel
private theorem f815 : scan 389 10 16 177147 164693 = true := fork1 389 9 16 177147 164693 (by decide) f813 f814
private theorem f816 : scan 389 11 14 59049 50746 = true := fork0 389 10 14 59049 50746 (by decide) f812 f815
private theorem f817 : scan 389 9 13 177147 60203 = true := by decide +kernel
private theorem f818 : scan 389 9 18 531441 446330 = true := by decide +kernel
private theorem f819 : scan 389 10 16 177147 120406 = true := fork0 389 9 16 177147 120406 (by decide) f817 f818
private theorem f820 : scan 389 9 18 531441 47749 = true := by decide +kernel
private theorem f821 : scan 389 8 20 1594323 1267366 = true := by decide +kernel
private theorem f822 : scan 389 8 25 4782969 1410614 = true := by decide +kernel
private theorem f823 : scan 389 9 23 1594323 940409 = true := fork1 389 8 23 1594323 940409 (by decide) f821 f822
private theorem f824 : scan 389 10 21 531441 95498 = true := fork0 389 9 21 531441 95498 (by decide) f820 f823
private theorem f825 : scan 389 11 19 177147 63665 = true := fork1 389 10 19 177147 63665 (by decide) f819 f824
private theorem f826 : scan 389 12 17 59049 42443 = true := fork1 389 11 17 59049 42443 (by decide) f816 f825
private theorem f827 : scan 389 13 15 19683 8612 = true := fork0 389 12 15 19683 8612 (by decide) f811 f826
private theorem f828 : scan 389 14 13 6561 5741 = true := fork1 389 13 13 6561 5741 (by decide) f802 f827
private theorem f829 : scan 389 15 11 2187 1640 = true := fork0 389 14 11 2187 1640 (by decide) f787 f828
private theorem f830 : scan 389 16 9 729 364 = true := fork0 389 15 9 729 364 (by decide) f764 f829
private theorem f831 : scan 389 12 2 2187 410 = true := by decide +kernel
private theorem f832 : scan 389 11 4 6561 5536 = true := by decide +kernel
private theorem f833 : scan 389 10 6 19683 13225 = true := by decide +kernel
private theorem f834 : scan 389 10 11 59049 10151 = true := by decide +kernel
private theorem f835 : scan 389 11 9 19683 6767 = true := fork1 389 10 9 19683 6767 (by decide) f833 f834
private theorem f836 : scan 389 12 7 6561 4511 = true := fork1 389 11 7 6561 4511 (by decide) f832 f835
private theorem f837 : scan 389 13 5 2187 820 = true := fork0 389 12 5 2187 820 (by decide) f831 f836
private theorem f838 : scan 389 11 4 6561 6356 = true := by decide +kernel
private theorem f839 : scan 389 10 6 19683 14455 = true := by decide +kernel
private theorem f840 : scan 389 10 11 59049 13841 = true := by decide +kernel
private theorem f841 : scan 389 11 9 19683 9227 = true := fork1 389 10 9 19683 9227 (by decide) f839 f840
private theorem f842 : scan 389 12 7 6561 6151 = true := fork1 389 11 7 6561 6151 (by decide) f838 f841
private theorem f843 : scan 389 10 6 19683 2153 = true := by decide +kernel
private theorem f844 : scan 389 10 11 59049 35984 = true := by decide +kernel
private theorem f845 : scan 389 11 9 19683 4306 = true := fork0 389 10 9 19683 4306 (by decide) f843 f844
private theorem f846 : scan 389 10 11 59049 50746 = true := by decide +kernel
private theorem f847 : scan 389 9 13 177147 120406 = true := by decide +kernel
private theorem f848 : scan 389 9 18 531441 95498 = true := by decide +kernel
private theorem f849 : scan 389 10 16 177147 63665 = true := fork1 389 9 16 177147 63665 (by decide) f847 f848
private theorem f850 : scan 389 11 14 59049 42443 = true := fork1 389 10 14 59049 42443 (by decide) f846 f849
private theorem f851 : scan 389 12 12 19683 8612 = true := fork0 389 11 12 19683 8612 (by decide) f845 f850
private theorem f852 : scan 389 13 10 6561 5741 = true := fork1 389 12 10 6561 5741 (by decide) f842 f851
private theorem f853 : scan 389 14 8 2187 1640 = true := fork0 389 13 8 2187 1640 (by decide) f837 f852
private theorem f854 : scan 389 11 4 6561 205 = true := by decide +kernel
private theorem f855 : scan 389 10 6 19683 15070 = true := by decide +kernel
private theorem f856 : scan 389 10 11 59049 15686 = true := by decide +kernel
private theorem f857 : scan 389 11 9 19683 10457 = true := fork1 389 10 9 19683 10457 (by decide) f855 f856
private theorem f858 : scan 389 12 7 6561 410 = true := fork0 389 11 7 6561 410 (by decide) f854 f857
private theorem f859 : scan 389 10 6 19683 2768 = true := by decide +kernel
private theorem f860 : scan 389 10 11 59049 37829 = true := by decide +kernel
private theorem f861 : scan 389 11 9 19683 5536 = true := fork0 389 10 9 19683 5536 (by decide) f859 f860
private theorem f862 : scan 389 10 11 59049 52591 = true := by decide +kernel
private theorem f863 : scan 389 9 13 177147 34600 = true := by decide +kernel
private theorem f864 : scan 389 9 18 531441 369521 = true := by decide +kernel
private theorem f865 : scan 389 10 16 177147 69200 = true := fork0 389 9 16 177147 69200 (by decide) f863 f864
private theorem f866 : scan 389 11 14 59049 46133 = true := fork1 389 10 14 59049 46133 (by decide) f862 f865
private theorem f867 : scan 389 12 12 19683 11072 = true := fork0 389 11 12 19683 11072 (by decide) f861 f866
private theorem f868 : scan 389 13 10 6561 820 = true := fork0 389 12 10 6561 820 (by decide) f858 f867
private theorem f869 : scan 389 10 6 19683 16300 = true := by decide +kernel
private theorem f870 : scan 389 10 11 59049 19376 = true := by decide +kernel
private theorem f871 : scan 389 11 9 19683 12917 = true := fork1 389 10 9 19683 12917 (by decide) f869 f870
private theorem f872 : scan 389 10 11 59049 34138 = true := by decide +kernel
private theorem f873 : scan 389 9 13 177147 95494 = true := by decide +kernel
private theorem f874 : scan 389 9 18 531441 20762 = true := by decide +kernel
private theorem f875 : scan 389 10 16 177147 13841 = true := fork1 389 9 16 177147 13841 (by decide) f873 f874
private theorem f876 : scan 389 11 14 59049 9227 = true := fork1 389 10 14 59049 9227 (by decide) f872 f875
private theorem f877 : scan 389 12 12 19683 6151 = true := fork1 389 11 12 19683 6151 (by decide) f871 f876
private theorem f878 : scan 389 10 11 59049 41519 = true := by decide +kernel
private theorem f879 : scan 389 9 13 177147 17992 = true := by decide +kernel
private theorem f880 : scan 389 9 18 531441 319697 = true := by decide +kernel
private theorem f881 : scan 389 10 16 177147 35984 = true := fork0 389 9 16 177147 35984 (by decide) f879 f880
private theorem f882 : scan 389 11 14 59049 23989 = true := fork1 389 10 14 59049 23989 (by decide) f878 f881
private theorem f883 : scan 389 9 13 177147 84422 = true := by decide +kernel
private theorem f884 : scan 389 9 18 531441 518987 = true := by decide +kernel
private theorem f885 : scan 389 10 16 177147 168844 = true := fork0 389 9 16 177147 168844 (by decide) f883 f884
private theorem f886 : scan 389 9 18 531441 120406 = true := by decide +kernel
private theorem f887 : scan 389 8 20 1594323 579190 = true := by decide +kernel
private theorem f888 : scan 389 8 25 4782969 4129055 = true := by decide +kernel
private theorem f889 : scan 389 9 23 1594323 1158380 = true := fork0 389 8 23 1594323 1158380 (by decide) f887 f888
private theorem f890 : scan 389 10 21 531441 240812 = true := fork0 389 9 21 531441 240812 (by decide) f886 f889
private theorem f891 : scan 389 11 19 177147 160541 = true := fork1 389 10 19 177147 160541 (by decide) f885 f890
private theorem f892 : scan 389 12 17 59049 47978 = true := fork0 389 11 17 59049 47978 (by decide) f882 f891
private theorem f893 : scan 389 13 15 19683 12302 = true := fork0 389 12 15 19683 12302 (by decide) f877 f892
private theorem f894 : scan 389 14 13 6561 1640 = true := fork0 389 13 13 6561 1640 (by decide) f868 f893
private theorem f895 : scan 389 15 11 2187 1093 = true := fork1 389 14 11 2187 1093 (by decide) f853 f894
private theorem f896 : scan 389 11 4 6561 410 = true := by decide +kernel
private theorem f897 : scan 389 10 6 19683 5536 = true := by decide +kernel
private theorem f898 : scan 389 10 11 59049 46133 = true := by decide +kernel
private theorem f899 : scan 389 11 9 19683 11072 = true := fork0 389 10 9 19683 11072 (by decide) f897 f898
private theorem f900 : scan 389 12 7 6561 820 = true := fork0 389 11 7 6561 820 (by decide) f896 f899
private theorem f901 : scan 389 10 6 19683 12917 = true := by decide +kernel
private theorem f902 : scan 389 10 11 59049 9227 = true := by decide +kernel
private theorem f903 : scan 389 11 9 19683 6151 = true := fork1 389 10 9 19683 6151 (by decide) f901 f902
private theorem f904 : scan 389 10 11 59049 23989 = true := by decide +kernel
private theorem f905 : scan 389 9 13 177147 168844 = true := by decide +kernel
private theorem f906 : scan 389 9 18 531441 240812 = true := by decide +kernel
private theorem f907 : scan 389 10 16 177147 160541 = true := fork1 389 9 16 177147 160541 (by decide) f905 f906
private theorem f908 : scan 389 11 14 59049 47978 = true := fork0 389 10 14 59049 47978 (by decide) f904 f907
private theorem f909 : scan 389 12 12 19683 12302 = true := fork0 389 11 12 19683 12302 (by decide) f903 f908
private theorem f910 : scan 389 13 10 6561 1640 = true := fork0 389 12 10 6561 1640 (by decide) f900 f909
private theorem f911 : scan 389 10 6 19683 6766 = true := by decide +kernel
private theorem f912 : scan 389 10 11 59049 49823 = true := by decide +kernel
private theorem f913 : scan 389 11 9 19683 13532 = true := fork0 389 10 9 19683 13532 (by decide) f911 f912
private theorem f914 : scan 389 10 11 59049 5536 = true := by decide +kernel
private theorem f915 : scan 389 9 13 177147 52591 = true := by decide +kernel
private theorem f916 : scan 389 9 18 531441 423494 = true := by decide +kernel
private theorem f917 : scan 389 10 16 177147 105182 = true := fork0 389 9 16 177147 105182 (by decide) f915 f916
private theorem f918 : scan 389 11 14 59049 11072 = true := fork0 389 10 14 59049 11072 (by decide) f914 f917
private theorem f919 : scan 389 12 12 19683 7381 = true := fork1 389 11 12 19683 7381 (by decide) f913 f918
private theorem f920 : scan 389 10 11 59049 12917 = true := by decide +kernel
private theorem f921 : scan 389 9 13 177147 152236 = true := by decide +kernel
private theorem f922 : scan 389 9 18 531441 190988 = true := by decide +kernel
private theorem f923 : scan 389 10 16 177147 127325 = true := fork1 389 9 16 177147 127325 (by decide) f921 f922
private theorem f924 : scan 389 11 14 59049 25834 = true := fork0 389 10 14 59049 25834 (by decide) f920 f923
private theorem f925 : scan 389 9 13 177147 41519 = true := by decide +kernel
private theorem f926 : scan 389 9 18 531441 390278 = true := by decide +kernel
private theorem f927 : scan 389 10 16 177147 83038 = true := fork0 389 9 16 177147 83038 (by decide) f925 f926
private theorem f928 : scan 389 9 18 531441 523138 = true := by decide +kernel
private theorem f929 : scan 389 8 20 1594323 1183288 = true := by decide +kernel
private theorem f930 : scan 389 8 25 4782969 1158380 = true := by decide +kernel
private theorem f931 : scan 389 9 23 1594323 772253 = true := fork1 389 8 23 1594323 772253 (by decide) f929 f930
private theorem f932 : scan 389 10 21 531441 514835 = true := fork1 389 9 21 531441 514835 (by decide) f928 f931
private theorem f933 : scan 389 11 19 177147 166076 = true := fork0 389 10 19 177147 166076 (by decide) f927 f932
private theorem f934 : scan 389 12 17 59049 51668 = true := fork0 389 11 17 59049 51668 (by decide) f924 f933
private theorem f935 : scan 389 13 15 19683 14762 = true := fork0 389 12 15 19683 14762 (by decide) f919 f934
private theorem f936 : scan 389 14 13 6561 3280 = true := fork0 389 13 13 6561 3280 (by decide) f910 f935
private theorem f937 : scan 389 10 6 19683 13532 = true := by decide +kernel
private theorem f938 : scan 389 10 11 59049 11072 = true := by decide +kernel
private theorem f939 : scan 389 11 9 19683 7381 = true := fork1 389 10 9 19683 7381 (by decide) f937 f938
private theorem f940 : scan 389 10 11 59049 25834 = true := by decide +kernel
private theorem f941 : scan 389 9 13 177147 83038 = true := by decide +kernel
private theorem f942 : scan 389 9 18 531441 514835 = true := by decide +kernel
private theorem f943 : scan 389 10 16 177147 166076 = true := fork0 389 9 16 177147 166076 (by decide) f941 f942
private theorem f944 : scan 389 11 14 59049 51668 = true := fork0 389 10 14 59049 51668 (by decide) f940 f943
private theorem f945 : scan 389 12 12 19683 14762 = true := fork0 389 11 12 19683 14762 (by decide) f939 f944
private theorem f946 : scan 389 10 11 59049 33215 = true := by decide +kernel
private theorem f947 : scan 389 9 13 177147 5536 = true := by decide +kernel
private theorem f948 : scan 389 9 18 531441 282329 = true := by decide +kernel
private theorem f949 : scan 389 10 16 177147 11072 = true := fork0 389 9 16 177147 11072 (by decide) f947 f948
private theorem f950 : scan 389 11 14 59049 7381 = true := fork1 389 10 14 59049 7381 (by decide) f946 f949
private theorem f951 : scan 389 9 13 177147 71966 = true := by decide +kernel
private theorem f952 : scan 389 9 18 531441 481619 = true := by decide +kernel
private theorem f953 : scan 389 10 16 177147 143932 = true := fork0 389 9 16 177147 143932 (by decide) f951 f952
private theorem f954 : scan 389 9 18 531441 83038 = true := by decide +kernel
private theorem f955 : scan 389 8 20 1594323 523138 = true := by decide +kernel
private theorem f956 : scan 389 8 25 4782969 3960899 = true := by decide +kernel
private theorem f957 : scan 389 9 23 1594323 1046276 = true := fork0 389 8 23 1594323 1046276 (by decide) f955 f956
private theorem f958 : scan 389 10 21 531441 166076 = true := fork0 389 9 21 531441 166076 (by decide) f954 f957
private theorem f959 : scan 389 11 19 177147 110717 = true := fork1 389 10 19 177147 110717 (by decide) f953 f958
private theorem f960 : scan 389 12 17 59049 14762 = true := fork0 389 11 17 59049 14762 (by decide) f950 f959
private theorem f961 : scan 389 13 15 19683 9841 = true := fork1 389 12 15 19683 9841 (by decide) f945 f960
private theorem f962 : scan 389 10 11 59049 7381 = true := by decide +kernel
private theorem f963 : scan 389 9 13 177147 143932 = true := by decide +kernel
private theorem f964 : scan 389 9 18 531441 166076 = true := by decide +kernel
private theorem f965 : scan 389 10 16 177147 110717 = true := fork1 389 9 16 177147 110717 (by decide) f963 f964
private theorem f966 : scan 389 11 14 59049 14762 = true := fork0 389 10 14 59049 14762 (by decide) f962 f965
private theorem f967 : scan 389 9 13 177147 33215 = true := by decide +kernel
private theorem f968 : scan 389 9 18 531441 365366 = true := by decide +kernel
private theorem f969 : scan 389 10 16 177147 66430 = true := fork0 389 9 16 177147 66430 (by decide) f967 f968
private theorem f970 : scan 389 9 18 531441 498226 = true := by decide +kernel
private theorem f971 : scan 389 8 20 1594323 1145920 = true := by decide +kernel
private theorem f972 : scan 389 8 25 4782969 1046276 = true := by decide +kernel
private theorem f973 : scan 389 9 23 1594323 697517 = true := fork1 389 8 23 1594323 697517 (by decide) f971 f972
private theorem f974 : scan 389 10 21 531441 465011 = true := fork1 389 9 21 531441 465011 (by decide) f970 f973
private theorem f975 : scan 389 11 19 177147 132860 = true := fork0 389 10 19 177147 132860 (by decide) f969 f974
private theorem f976 : scan 389 12 17 59049 29524 = true := fork0 389 11 17 59049 29524 (by decide) f966 f975
private theorem f977 : scan 389 9 13 177147 66430 = true := by decide +kernel
private theorem f978 : scan 389 9 18 531441 465011 = true := by decide +kernel
private theorem f979 : scan 389 10 16 177147 132860 = true := fork0 389 9 16 177147 132860 (by decide) f977 f978
private theorem f980 : scan 389 9 18 531441 66430 = true := by decide +kernel
private theorem f981 : scan 389 8 20 1594323 498226 = true := by decide +kernel
private theorem f982 : scan 389 8 25 4782969 3886163 = true := by decide +kernel
private theorem f983 : scan 389 9 23 1594323 996452 = true := fork0 389 8 23 1594323 996452 (by decide) f981 f982
private theorem f984 : scan 389 10 21 531441 132860 = true := fork0 389 9 21 531441 132860 (by decide) f980 f983
private theorem f985 : scan 389 11 19 177147 88573 = true := fork1 389 10 19 177147 88573 (by decide) f979 f984
private theorem f986 : scan 389 9 18 531441 132860 = true := by decide +kernel
private theorem f987 : scan 389 8 20 1594323 597871 = true := by decide +kernel
private theorem f988 : scan 389 8 25 4782969 4185098 = true := by decide +kernel
private theorem f989 : scan 389 9 23 1594323 1195742 = true := fork0 389 8 23 1594323 1195742 (by decide) f987 f988
private theorem f990 : scan 389 10 21 531441 265720 = true := fork0 389 9 21 531441 265720 (by decide) f986 f989
private theorem f991 : scan 389 8 20 1594323 1195742 = true := by decide +kernel
private theorem f992 : scan 389 8 25 4782969 1195742 = true := by decide +kernel
private theorem f993 : scan 389 9 23 1594323 797161 = true := fork1 389 8 23 1594323 797161 (by decide) f991 f992
private theorem f994 : scan 389 8 25 4782969 2391484 = true := by decide +kernel
private theorem f995 : scan 389 8 30 14348907 14348906 = true := by decide +kernel
private theorem f996 : scan 389 9 28 4782969 4782968 = true := fork0 389 8 28 4782969 4782968 (by decide) f994 f995
private theorem f997 : scan 389 10 26 1594323 1594322 = true := fork0 389 9 26 1594323 1594322 (by decide) f993 f996
private theorem f998 : scan 389 11 24 531441 531440 = true := fork0 389 10 24 531441 531440 (by decide) f990 f997
private theorem f999 : scan 389 12 22 177147 177146 = true := fork0 389 11 22 177147 177146 (by decide) f985 f998
private theorem f1000 : scan 389 13 20 59049 59048 = true := fork0 389 12 20 59049 59048 (by decide) f976 f999
private theorem f1001 : scan 389 14 18 19683 19682 = true := fork0 389 13 18 19683 19682 (by decide) f961 f1000
private theorem f1002 : scan 389 15 16 6561 6560 = true := fork0 389 14 16 6561 6560 (by decide) f936 f1001
private theorem f1003 : scan 389 16 14 2187 2186 = true := fork0 389 15 14 2187 2186 (by decide) f895 f1002
private theorem f1004 : scan 389 17 12 729 728 = true := fork0 389 16 12 729 728 (by decide) f830 f1003
private theorem f1005 : scan 389 18 10 243 242 = true := fork0 389 17 10 243 242 (by decide) f731 f1004
private theorem f1006 : scan 389 19 8 81 80 = true := fork0 389 18 8 81 80 (by decide) f586 f1005
private theorem f1007 : scan 389 20 6 27 26 = true := fork0 389 19 6 27 26 (by decide) f393 f1006
private theorem f1008 : scan 389 21 4 9 8 = true := fork0 389 20 4 9 8 (by decide) f198 f1007
private theorem f1009 : scan 389 22 2 3 2 = true := fork0 389 21 2 3 2 (by decide) f1 f1008

theorem checked : scan 389 22 2 3 2 = true := f1009

#print axioms checked
end CollatzLocal.WinterFloor.At23
end
