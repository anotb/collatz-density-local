module

public import Level.Count.Power.PowerPathLongBlockAA
public import Level.Count.Power.PowerPathLongBlockAB
public import Level.Count.Power.PowerPathLongBlockAC
public import Level.Count.Power.PowerPathLongBlockAD
public import Level.Count.Power.PowerPathLongBlockAE
public import Level.Count.Power.PowerPathLongBlockAF
public import Level.Count.Power.PowerPathLongBlockAG
public import Level.Count.Power.PowerPathLongBlockAH
public import Level.Count.Power.PowerPathLongBlockAI
public import Level.Count.Power.PowerPathLongBlockAJ
public import Level.Count.Power.PowerPathLongBlockAK
public import Level.Count.Power.PowerPathLongBlockAL
public import Level.Count.Power.PowerPathLongBlockAM
public import Level.Count.Power.PowerPathLongBlockAN
public import Level.Count.Power.PowerPathLongBlockAO
public import Level.Count.Power.PowerPathLongBlockAP
public import Level.Count.Power.PowerPathLongBlockAQ
public import Level.Count.Power.PowerPathLongBlockAR
public import Level.Count.Power.PowerPathLongBlockAS
public import Level.Count.Power.PowerPathLongBlockAT
public import Level.Count.Power.PowerPathLongBlockAU
public import Level.Count.Power.PowerPathLongBlockAV
public import Level.Count.Power.PowerPathLongBlockAW
public import Level.Count.Power.PowerPathLongBlockAX
public import Level.Count.Power.PowerPathLongBlockAY
public import Level.Count.Power.PowerPathLongBlockAZ
public import Level.Count.Power.PowerPathLongBlockBA
public import Level.Count.Power.PowerPathLongBlockBB
public import Level.Count.Power.PowerPathLongBlockBC
public import Level.Count.Power.PowerPathLongBlockBD
public import Level.Count.Power.PowerPathLongBlockBE
public import Level.Count.Power.PowerPathLongBlockBF
public import Level.Count.Power.PowerPathLongBlockBG
public import Level.Count.Power.PowerPathLongBlockBH
public import Level.Count.Power.PowerPathLongBlockBI
public import Level.Count.Power.PowerPathLongBlockBJ
public import Level.Count.Power.PowerPathLongBlockBK
public import Level.Count.Power.PowerPathLongBlockBL
public import Level.Count.Power.PowerPathLongBlockBM
public import Level.Count.Power.PowerPathLongBlockBN
public import Level.Count.Power.PowerPathLongBlockBO
public import Level.Count.Power.PowerPathLongBlockBP
public import Level.Count.Power.PowerPathLongBlockBQ

/-! # The finite odd-part family through depth 190 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerPath

open CollatzPosDens

set_option maxRecDepth 10000

set_option maxHeartbeats 3000000 in
-- The eligible numerators are exactly the positive residues 1 and 5 modulo six.
theorem longFamily : Family 128 270 300 190 44 := by
  intro a ha hb hc
  rcases lt_or_ge a 65 with ht | ht
  · rcases lt_or_ge a 31 with ht | ht
    · rcases lt_or_ge a 17 with ht | ht
      · rcases show a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 ∨ a = 13 by omega with
          rfl | rfl | rfl | rfl | rfl
        · exact long1Bound
        · exact long5Bound
        · exact long7Bound
        · exact long11Bound
        · exact long13Bound
      · rcases show a = 17 ∨ a = 19 ∨ a = 23 ∨ a = 25 ∨ a = 29 by omega with
          rfl | rfl | rfl | rfl | rfl
        · exact long17Bound
        · exact long19Bound
        · exact long23Bound
        · exact long25Bound
        · exact long29Bound
    · rcases lt_or_ge a 47 with ht | ht
      · rcases show a = 31 ∨ a = 35 ∨ a = 37 ∨ a = 41 ∨ a = 43 by omega with
          rfl | rfl | rfl | rfl | rfl
        · exact long31Bound
        · exact long35Bound
        · exact long37Bound
        · exact long41Bound
        · exact long43Bound
      · rcases show a = 47 ∨ a = 49 ∨ a = 53 ∨ a = 55 ∨ a = 59 ∨ a = 61 by omega with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact long47Bound
        · exact long49Bound
        · exact long53Bound
        · exact long55Bound
        · exact long59Bound
        · exact long61Bound
  · rcases lt_or_ge a 97 with ht | ht
    · rcases lt_or_ge a 79 with ht | ht
      · rcases show a = 65 ∨ a = 67 ∨ a = 71 ∨ a = 73 ∨ a = 77 by omega with
          rfl | rfl | rfl | rfl | rfl
        · exact long65Bound
        · exact long67Bound
        · exact long71Bound
        · exact long73Bound
        · exact long77Bound
      · rcases show a = 79 ∨ a = 83 ∨ a = 85 ∨ a = 89 ∨ a = 91 ∨ a = 95 by omega with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact long79Bound
        · exact long83Bound
        · exact long85Bound
        · exact long89Bound
        · exact long91Bound
        · exact long95Bound
    · rcases lt_or_ge a 113 with ht | ht
      · rcases show a = 97 ∨ a = 101 ∨ a = 103 ∨ a = 107 ∨ a = 109 by omega with
          rfl | rfl | rfl | rfl | rfl
        · exact long97Bound
        · exact long101Bound
        · exact long103Bound
        · exact long107Bound
        · exact long109Bound
      · rcases show a = 113 ∨ a = 115 ∨ a = 119 ∨ a = 121 ∨ a = 125 ∨ a = 127 by omega with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact long113Bound
        · exact long115Bound
        · exact long119Bound
        · exact long121Bound
        · exact long125Bound
        · exact long127Bound

theorem long_strict {s u : ℕ} {a : ℤ} (hs : 22 ≤ s) (ht : s ≤ 190) (hu : u ≤ 300)
    (hq : 9 * (s + 44) ≤ 4 * (270 + u)) (hp : 0 < a) (ha : Odd a) (hz : a < 128)
    (hb : 2 ^ (u+1) * a ≤ (3 : ℤ) ^ s) (hy : IsUnit (a : ResidueGroup s)) :
    ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ < PowerLocal.C s :=
  longFamily.strict hs ht hu hq hp ha (by exact_mod_cast hz) hb hy

end CollatzLocal.Narrow.PowerPath
end
