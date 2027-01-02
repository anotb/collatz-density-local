module
public import FanTideStart

/-! Two initial comparisons and the 531-mark suffix at deficit 74. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Melt.TwinStart
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
set_option maxRecDepth 18000
set_option maxHeartbeats 130000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

namespace D74
def f0 : ℕ → ℚ := fracAt
  [52659831,52281999,51883917,51464479,51022510,50556766,50065925,49548583,49003244,48428316,47822102,47182787,46508431,45796953,45046118,44253524,43416574,42532463,41598141,40610291,39565281,38459124,37287413,36045253,34727163,33326964,31837610,30250987,28557612,26746222,24803165,22711463,20449315,17987522,15284732,12277730,8859814,4862767] 18

def f1 : ℕ → ℚ := fracAt
  [83321271,83041256,82741987,82422058,82079948,81714012,81322466,80903369,80454612,79973900,79458722,78906337,78313742,77677630,76994369,76259933,75469871,74619224,73702455,72713347,71644894,70489137,69236997,67878021,66400078,64788942,63027744,61096190,58969474,56616651,53998179,51061953,47736553,43918849,39448615,34048235,27139562,16921430] 37

def f2 (_ : ℕ) : ℚ := 1/2^74

theorem r1ok : ∀ j : Fin 38, Test p1 r1 f0 f1 38 j := by decide +kernel

theorem r2ok : ∀ j : Fin 38, Test p2 r2 f1 f2 38 j := by decide +kernel

theorem transfer {E : Finset ℕ} (hi : Stage.fraction 2091 E ≤ 52441710/(100000000*2^18))
    (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    Progress (Target E) 3762 4825 1671 4899 118 22 (1 / 2^74) := by
  have h0 : Budget 38 (Target E) 2091 0 0 0 0 0 f0 :=
    ⟨0,by decide,E,hi.trans (by decide +kernel : (52441710/(100000000*2^18)) ≤ f0 0),initial E⟩
  have h1 := trimStep (p:=p1) (N:=38) (g:=f1) h (.inl rfl) good1 (by decide)
    (fun j hj => r1ok ⟨j,hj⟩) h0
  have h2 := trimStep (p:=p2) (N:=38) (g:=f2) h (.inr (.inl rfl)) good2 (by decide)
    (fun j hj => r2ok ⟨j,hj⟩) h1
  exact trimSpend (D:=1/2^74) h2 (fun _ _ => le_rfl)

#print axioms transfer
end D74

end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Melt.TwinStart

namespace CollatzLocal.Narrow.DensityRoute.Port.TwinStart
open Stage Stage.Physical.Clock.Shift.Amber
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 2000000

theorem ready74 (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      (∀ y, Stage.Target E y → ∃ v : BWord,
        (v.length = 14578 ∧ ones v = 531) ∧ BValid (y:ℚ) v ∧
          clockSrc y v % 3^37 = 231286882018804460 ∧
            Calendar.Raised.Pass 0 (clockSrc y v % 3^1560)) ∧
      Stage.Physical.Clock.Shift.Gate.Code.Progress (Stage.Target E) 3762 4825 1671 4899 118 22 (1 / 2^74) := by
  have cell : Summit.Cell (Long.native 2022 (Calendar.Raised.Pass 0)) 1560 37 1292 1240676 :=
    CollatzInterval.tide_source 8684 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have step : (100000000:ℕ)^65536 ≤ 52441710^65536*2^61028 := by decide +kernel
  obtain ⟨E,hs,hf,hw⟩ := TideStart.opening (w:=14578) (l:=18) cell step (by decide) (by decide)
  exact ⟨E,hs,hw,Stage.Physical.Clock.Shift.Gate.Code.Melt.TwinStart.D74.transfer hf h⟩

#print axioms ready74

end CollatzLocal.Narrow.DensityRoute.Port.TwinStart
end
