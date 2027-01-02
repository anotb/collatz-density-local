module
public import FanBudgetStartCut

/-! Two adaptive Melt sweeps on the 2091-trit opening. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Melt.TideStart
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
set_option maxRecDepth 18000
set_option maxHeartbeats 130000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

namespace D90
def f0 : ℕ → ℚ := fracAt
  [56135548,55943654,55741479,55528479,55304080,55067676,54818630,54556269,54279882,53988722,53681996,53358869,53018459,52659831,52281999,51883917,51464479,51022510,50556766,50065925,49548583,49003244,48428316,47822102,47182787,46508431,45796953,45046118,44253524,43416574,42532463,41598141,40610291,39565281,38459124,37287413,36045253,34727163,33326964,31837610,30250987,28557612,26746222,24803165,22711463,20449315,17987522,15284732,12277730,8859814,4862767] 22

def f1 : ℕ → ℚ := fracAt
  [85691015,85571116,85443235,85306825,85161302,85006041,84840368,84663564,84474854,84273404,84058321,83828644,83583332,83321271,83041256,82741987,82422058,82079948,81714012,81322466,80903369,80454612,79973900,79458722,78906337,78313742,77677630,76994369,76259933,75469871,74619224,73702455,72713347,71644894,70489137,69236997,67878021,66400078,64788942,63027744,61096190,58969474,56616651,53998179,51061953,47736553,43918849,39448615,34048235,27139562,16921430] 45

def f2 (_ : ℕ) : ℚ := 1/2^90

theorem r1ok : ∀ j : Fin 51, Test p1 r1 f0 f1 51 j := by decide +kernel

theorem r2ok : ∀ j : Fin 51, Test p2 r2 f1 f2 51 j := by decide +kernel

theorem transfer {E : Finset ℕ} (hi : Stage.fraction 2091 E ≤ 55978059/(100000000*2^22))
    (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    Progress (Target E) 3762 4864 1671 4899 118 22 (1 / 2^90) := by
  have h0 : Budget 51 (Target E) 2091 0 0 0 0 0 f0 :=
    ⟨0,by decide,E,hi.trans (by decide +kernel : (55978059/(100000000*2^22)) ≤ f0 0),initial E⟩
  have h1 := trimStep (p:=p1) (N:=51) (g:=f1) h (.inl rfl) good1 (by decide)
    (fun j hj => r1ok ⟨j,hj⟩) h0
  have h2 := trimStep (p:=p2) (N:=51) (g:=f2) h (.inr (.inl rfl)) good2 (by decide)
    (fun j hj => r2ok ⟨j,hj⟩) h1
  exact trimSpend (D:=1/2^90) h2 (fun _ _ => le_rfl)

#print axioms transfer
end D90

namespace D95
def f0 : ℕ → ℚ := fracAt
  [39675836,39108772,38510493,37879119,37212629,36508841,35765395,34979727,34149048,33270303,32340139,31354852,30310323,29201947,28024524,26772132,25437946,24013993,22490802,20856893,19097988,17195755,15125642,12852876,10324299,7450185,4089083] 23

def f1 : ℕ → ℚ := fracAt
  [55795206,55376177,54926379,54443240,53923916,53365257,52763759,52115505,51416101,50660590,49843346,48957949,47997009,46951945,45812700,44567345,43201530,41697714,40034017,38182478,36106253,33754840,31055315,27894383,24075738,19190568,11965258] 47

def f2 (_ : ℕ) : ℚ := 1/2^95

theorem r1ok : ∀ j : Fin 27, Test p1 r1 f0 f1 27 j := by decide +kernel

theorem r2ok : ∀ j : Fin 27, Test p2 r2 f1 f2 27 j := by decide +kernel

theorem transfer {E : Finset ℕ} (hi : Stage.fraction 2091 E ≤ 39604660/(100000000*2^23))
    (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    Progress (Target E) 3762 4792 1671 4899 118 22 (1 / 2^95) := by
  have h0 : Budget 27 (Target E) 2091 0 0 0 0 0 f0 :=
    ⟨0,by decide,E,hi.trans (by decide +kernel : (39604660/(100000000*2^23)) ≤ f0 0),initial E⟩
  have h1 := trimStep (p:=p1) (N:=27) (g:=f1) h (.inl rfl) good1 (by decide)
    (fun j hj => r1ok ⟨j,hj⟩) h0
  have h2 := trimStep (p:=p2) (N:=27) (g:=f2) h (.inr (.inl rfl)) good2 (by decide)
    (fun j hj => r2ok ⟨j,hj⟩) h1
  exact trimSpend (D:=1/2^95) h2 (fun _ _ => le_rfl)

#print axioms transfer
end D95

namespace D96
def f0 : ℕ → ℚ := fracAt
  [79387654,79116275,78830357,78529129,78211780,77877455,77525251,77154216,76763347,76351583,75917807,75460837,74979424,74472248,73937913,73374940,72781764,72156726,71498065,70803911,70072278,69301053,68487982,67630666,66726538,65772854,64766672,63704832,62583934,61400309,60149986,58828656,57431625,55953758,54389415,52732366,50975686,49111626,47131445,45025181,42781357,40386563,37824871,35076973,32118860,28919699,25438198,21615876,17363333,12529669,6876991] 24

def f1 : ℕ → ℚ := fracAt
  [85691015,85571116,85443235,85306825,85161302,85006041,84840368,84663564,84474854,84273404,84058321,83828644,83583332,83321271,83041256,82741987,82422058,82079948,81714012,81322466,80903369,80454612,79973900,79458722,78906337,78313742,77677630,76994369,76259933,75469871,74619224,73702455,72713347,71644894,70489137,69236997,67878021,66400078,64788942,63027744,61096190,58969474,56616651,53998179,51061953,47736553,43918849,39448615,34048235,27139562,16921430] 48

def f2 (_ : ℕ) : ℚ := 1/2^96

theorem r1ok : ∀ j : Fin 51, Test p1 r1 f0 f1 51 j := by decide +kernel

theorem r2ok : ∀ j : Fin 51, Test p2 r2 f1 f2 51 j := by decide +kernel

theorem transfer {E : Finset ℕ} (hi : Stage.fraction 2091 E ≤ 79209319/(100000000*2^24))
    (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    Progress (Target E) 3762 4864 1671 4899 118 22 (1 / 2^96) := by
  have h0 : Budget 51 (Target E) 2091 0 0 0 0 0 f0 :=
    ⟨0,by decide,E,hi.trans (by decide +kernel : (79209319/(100000000*2^24)) ≤ f0 0),initial E⟩
  have h1 := trimStep (p:=p1) (N:=51) (g:=f1) h (.inl rfl) good1 (by decide)
    (fun j hj => r1ok ⟨j,hj⟩) h0
  have h2 := trimStep (p:=p2) (N:=51) (g:=f2) h (.inr (.inl rfl)) good2 (by decide)
    (fun j hj => r2ok ⟨j,hj⟩) h1
  exact trimSpend (D:=1/2^96) h2 (fun _ _ => le_rfl)

#print axioms transfer
end D96

end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Melt.TideStart
end
