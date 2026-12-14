module

public import Level.Count.Power.PowerGuardPieceAA
public import Level.Count.Power.PowerGuardPieceAB
public import Level.Count.Power.PowerGuardPieceAC
public import Level.Count.Power.PowerGuardPieceAD
public import Level.Count.Power.PowerGuardPieceAE
public import Level.Count.Power.PowerGuardPieceAF
public import Level.Count.Power.PowerGuardPieceAG
public import Level.Count.Power.PowerGuardPieceAH
public import Level.Count.Power.PowerGuardPieceAI
public import Level.Count.Power.PowerGuardPieceAJ
public import Level.Count.Power.PowerGuardPieceAK
public import Level.Count.Power.PowerGuardPieceAL
public import Level.Count.Power.PowerGuardPieceAM
public import Level.Count.Power.PowerGuardPieceAN
public import Level.Count.Power.PowerGuardPieceAO
public import Level.Count.Power.PowerGuardPieceAP
public import Level.Count.Power.PowerGuardPieceAQ
public import Level.Count.Power.PowerGuardPieceAR
public import Level.Count.Power.PowerGuardPieceAS
public import Level.Count.Power.PowerGuardPieceAT

/-! # All short guarded intervals -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxHeartbeats 2000000 in
-- Restrict to the thirty-eight short skips.
theorem shortFace {u : ℕ} (hl : 23 ≤ u) (hr : u ≤ 60) :
    Face (Guard 128 52) u 1 1 1 4 := by
  rcases lt_or_ge u 42 with ht | ht
  · rcases lt_or_ge u 32 with ht | ht
    · rcases show u = 23 ∨ u = 24 ∨ u = 25 ∨ u = 26 ∨ u = 27 ∨ u = 28 ∨ u = 29 ∨ u = 30 ∨ u = 31 by omega with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact face23
      · exact face24
      · exact face25
      · exact face26
      · exact face27
      · exact face28
      · exact face29
      · exact face30
      · exact face31
    · rcases lt_or_ge u 37 with ht | ht
      · rcases show u = 32 ∨ u = 33 ∨ u = 34 ∨ u = 35 ∨ u = 36 by omega with
          rfl | rfl | rfl | rfl | rfl
        · exact face32
        · exact face33
        · exact face34
        · exact face35
        · exact face36
      · rcases show u = 37 ∨ u = 38 ∨ u = 39 ∨ u = 40 ∨ u = 41 by omega with
          rfl | rfl | rfl | rfl | rfl
        · exact face37
        · exact face38
        · exact face39
        · exact face40
        · exact face41
  · rcases lt_or_ge u 51 with ht | ht
    · rcases show u = 42 ∨ u = 43 ∨ u = 44 ∨ u = 45 ∨ u = 46 ∨ u = 47 ∨ u = 48 ∨ u = 49 ∨ u = 50 by omega with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact face42
      · exact face43
      · exact face44
      · exact face45
      · exact face46
      · exact face47
      · exact face48
      · exact face49
      · exact face50
    · rcases lt_or_ge u 56 with ht | ht
      · rcases show u = 51 ∨ u = 52 ∨ u = 53 ∨ u = 54 ∨ u = 55 by omega with
          rfl | rfl | rfl | rfl | rfl
        · exact face51
        · exact face52
        · exact face53
        · exact face54
        · exact face55
      · rcases show u = 56 ∨ u = 57 ∨ u = 58 ∨ u = 59 ∨ u = 60 by omega with
          rfl | rfl | rfl | rfl | rfl
        · exact face56
        · exact face57
        · exact face58
        · exact face59
        · exact face60

end CollatzLocal.Narrow.PowerGuard
end
