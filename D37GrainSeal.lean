module
public import D37GrainGrid
public import WideRate
public import WideMin
public import WideTip
public import WideC000
public import WideC001
public import WideC002
public import WideC003
public import WideC004
public import WideC005
public import WideC006
public import WideC007
public import WideC008
public import WideC010
public import WideC011
public import WideC012
public import WideC013
public import WideC014
public import WideC015
public import WideC016
public import WideC017
public import WideC018
public import WideC020
public import WideC021
public import WideC022
public import WideC023
public import WideC024
public import WideC025
public import WideC026
public import WideC027
public import WideC028
public import WideC030
public import WideC031
public import WideC032
public import WideC033
public import WideC034
public import WideC035
public import WideC036
public import WideC037
public import WideC038
public import WideC040
public import WideC041
public import WideC042
public import WideC043
public import WideC044
public import WideC045
public import WideC046
public import WideC047
public import WideC048
public import WideC050
public import WideC051
public import WideC052
public import WideC053
public import WideC054
public import WideC055
public import WideC056
public import WideC057
public import WideC058
public import WideC060
public import WideC061
public import WideC062
public import WideC063
public import WideC064
public import WideC065
public import WideC066
public import WideC067
public import WideC068
public import WideC070
public import WideC071
public import WideC072
public import WideC073
public import WideC074
public import WideC075
public import WideC076
public import WideC077
public import WideC078
public import WideC080
public import WideC081
public import WideC082
public import WideC083
public import WideC084
public import WideC085
public import WideC086
public import WideC087
public import WideC088
public import WideC090
public import WideC091
public import WideC092
public import WideC093
public import WideC094
public import WideC095
public import WideC096
public import WideC097
public import WideC098

/-! All 3,874,204,890 row inequalities and the same number of projection bounds. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide
open Pack CollatzLocal.Batch
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private noncomputable def fullRows (c : ℕ) : ℕ → ℕ :=
  (if c < 5 then (if c < 2 then (if c < 1 then full0 else full1) else (if c < 3 then full2 else (if c < 4 then full3 else full4))) else (if c < 7 then (if c < 6 then full5 else full6) else (if c < 8 then full7 else (if c < 9 then full8 else full9))))

private noncomputable def lowRows (c : ℕ) : ℕ → ℕ :=
  (if c < 5 then (if c < 2 then (if c < 1 then low0 else low1) else (if c < 3 then low2 else (if c < 4 then low3 else low4))) else (if c < 7 then (if c < 6 then low5 else low6) else (if c < 8 then low7 else (if c < 9 then low8 else low9))))

private theorem credit0 : ∀ h < 6561, fast 19683 6561 15 76501058 0 0 full0 full2 low0 low0 h = true :=
  merge9 (f:=fast 19683 6561 15 76501058 0 0 full0 full2 low0 low0) ready0_0 ready0_1 ready0_2 ready0_3 ready0_4 ready0_5 ready0_6 ready0_7 ready0_8

private theorem credit1 : ∀ h < 6561, fast 19683 6561 15 76501058 206874221 387518636 full1 full3 low1 low0 h = true :=
  merge9 (f:=fast 19683 6561 15 76501058 206874221 387518636 full1 full3 low1 low0) ready1_0 ready1_1 ready1_2 ready1_3 ready1_4 ready1_5 ready1_6 ready1_7 ready1_8

private theorem credit2 : ∀ h < 6561, fast 19683 6561 15 76501058 206874221 387518636 full2 full4 low2 low1 h = true :=
  merge9 (f:=fast 19683 6561 15 76501058 206874221 387518636 full2 full4 low2 low1) ready2_0 ready2_1 ready2_2 ready2_3 ready2_4 ready2_5 ready2_6 ready2_7 ready2_8

private theorem credit3 : ∀ h < 6561, fast 19683 6561 15 76501058 206874221 387518636 full3 full5 low3 low2 h = true :=
  merge9 (f:=fast 19683 6561 15 76501058 206874221 387518636 full3 full5 low3 low2) ready3_0 ready3_1 ready3_2 ready3_3 ready3_4 ready3_5 ready3_6 ready3_7 ready3_8

private theorem credit4 : ∀ h < 6561, fast 19683 6561 15 76501058 206874221 387518636 full4 full6 low4 low3 h = true :=
  merge9 (f:=fast 19683 6561 15 76501058 206874221 387518636 full4 full6 low4 low3) ready4_0 ready4_1 ready4_2 ready4_3 ready4_4 ready4_5 ready4_6 ready4_7 ready4_8

private theorem credit5 : ∀ h < 6561, fast 19683 6561 15 76501058 206874221 387518636 full5 full7 low5 low4 h = true :=
  merge9 (f:=fast 19683 6561 15 76501058 206874221 387518636 full5 full7 low5 low4) ready5_0 ready5_1 ready5_2 ready5_3 ready5_4 ready5_5 ready5_6 ready5_7 ready5_8

private theorem credit6 : ∀ h < 6561, fast 19683 6561 15 76501058 206874221 387518636 full6 full8 low6 low5 h = true :=
  merge9 (f:=fast 19683 6561 15 76501058 206874221 387518636 full6 full8 low6 low5) ready6_0 ready6_1 ready6_2 ready6_3 ready6_4 ready6_5 ready6_6 ready6_7 ready6_8

private theorem credit7 : ∀ h < 6561, fast 19683 6561 15 76501058 206874221 387518636 full7 full9 low7 low6 h = true :=
  merge9 (f:=fast 19683 6561 15 76501058 206874221 387518636 full7 full9 low7 low6) ready7_0 ready7_1 ready7_2 ready7_3 ready7_4 ready7_5 ready7_6 ready7_7 ready7_8

private theorem credit8 : ∀ h < 6561, fast 19683 6561 15 76501058 206874221 387518636 full8 full9 low8 low7 h = true :=
  merge9 (f:=fast 19683 6561 15 76501058 206874221 387518636 full8 full9 low8 low7) ready8_0 ready8_1 ready8_2 ready8_3 ready8_4 ready8_5 ready8_6 ready8_7 ready8_8

private theorem credit9 : ∀ h < 6561, fast 19683 6561 15 76501058 206874221 387518636 full9 full9 low9 low8 h = true :=
  merge9 (f:=fast 19683 6561 15 76501058 206874221 387518636 full9 full9 low9 low8) ready9_0 ready9_1 ready9_2 ready9_3 ready9_4 ready9_5 ready9_6 ready9_7 ready9_8

private theorem coverage (c : ℕ) (hc : c ≤ 9) : ∀ h < 6561,
    fast 19683 6561 15 rate.a (if c = 0 then 0 else rate.b) (if c = 0 then 0 else rate.d)
      (fullRows c) (fullRows (min 9 (c+2))) (lowRows c) (lowRows (c-1)) h = true := by
  have h : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact credit0
  · exact credit1
  · exact credit2
  · exact credit3
  · exact credit4
  · exact credit5
  · exact credit6
  · exact credit7
  · exact credit8
  · exact credit9

theorem supported : Support rate 59 156604 134217727 :=
  confirm_grid (C:=9) (n:=19683) (k:=15) (r:=6561) (u:=fullRows) (s:=lowRows)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change 134217727 ≤ 59 * digit (clean 19683 (full1 5)) 0
        simpa only [digit,pow_zero,Nat.div_one] using root)
    (by decide) floor0 coverage

theorem verified : Certificate rate 59 := supported.cert

#print axioms supported
#print axioms verified
end CollatzLocal.Narrow.RangePlus.Wide
end
