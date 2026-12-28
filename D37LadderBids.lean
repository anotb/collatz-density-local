module
public import D37SlopeBudget
public import D37MeanSeed
public import D37SeedMask
public import D37LadderLimits
public import D37PremiumFeed

/-! Conditional opening proportions from a single mean and a
single fluctuation proof. A tolerance is measured in units of 1/8192. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Ladder
open Finset _root_.CollatzLocal.Narrow.DensityRoute.Port.Seed
open Seed.Fluctuation.Slope (relaxed)
noncomputable section
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 12000
set_option maxRecDepth 17000

def tangent (i : ℕ) : Bid :=
  if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then (⟨20,249,40840835320634,13045121199,107272494358187,1906826174071⟩) else (⟨20,253,38326889987926,32525131273,101944131905825,1823859938830⟩)) else (if i < 3 then (⟨20,255,37025889991533,52086134322,97305919964235,1751349421796⟩) else (⟨20,257,35699505293321,82776280488,89601212269197,1629840831249⟩))) else (if i < 6 then (if i < 5 then (⟨20,259,34350700738553,129587831142,80772833314214,1488378992076⟩) else (⟨20,260,33668808539862,160995577087,70409414848071,1318586573845⟩)) else (if i < 7 then (⟨20,262,32291853717394,244565515061,59729427073654,1138746343286⟩) else (if i < 8 then (⟨20,264,30899710378091,363232259732,46619237920754,909853282861⟩) else (⟨20,265,30198818686685,438825030800,36384488567181,724138324736⟩))))) else (if i < 13 then (if i < 11 then (if i < 10 then (⟨20,266,29495173293357,527046361995,27021650137164,548035499470⟩) else (⟨20,266,29495173293357,527046361995,19003066598584,392002421381⟩)) else (if i < 12 then (⟨20,267,28789114525954,629296052099,13315451865550,278148123779⟩) else (⟨20,267,28789114525954,629296052099,10233179862815,215250258503⟩))) else (if i < 15 then (if i < 14 then (⟨20,267,28789114525954,629296052099,8214710946954,173583841161⟩) else (⟨20,268,28080979454039,746996262020,6245323520108,132562345918⟩)) else (if i < 16 then (⟨20,268,28080979454039,746996262020,4998870534179,106419610292⟩) else (if i < 17 then (⟨20,268,28080979454039,746996262020,3646762917302,77885151743⟩) else (⟨20,268,28080979454039,746996262020,2323989875446,49791217655⟩)))))

theorem sound : ∀ i < 18, (tangent i).room 0 relaxed (widths i) (shares i) ∧
    188 ≤ (tangent i).first ∧ (tangent i).first ≤ relaxed.hi := by decide +kernel

theorem entry0 : Price.checks (tangent 0) relaxed.hi := by decide +kernel
theorem entry1 : Price.checks (tangent 1) relaxed.hi := by decide +kernel
theorem entry2 : Price.checks (tangent 2) relaxed.hi := by decide +kernel
theorem entry3 : Price.checks (tangent 3) relaxed.hi := by decide +kernel
theorem entry4 : Price.checks (tangent 4) relaxed.hi := by decide +kernel
theorem entry5 : Price.checks (tangent 5) relaxed.hi := by decide +kernel
theorem entry6 : Price.checks (tangent 6) relaxed.hi := by decide +kernel
theorem entry7 : Price.checks (tangent 7) relaxed.hi := by decide +kernel
theorem entry8 : Price.checks (tangent 8) relaxed.hi := by decide +kernel
theorem entry9 : Price.checks (tangent 9) relaxed.hi := by decide +kernel
theorem entry10 : Price.checks (tangent 10) relaxed.hi := by decide +kernel
theorem entry11 : Price.checks (tangent 11) relaxed.hi := by decide +kernel
theorem entry12 : Price.checks (tangent 12) relaxed.hi := by decide +kernel
theorem entry13 : Price.checks (tangent 13) relaxed.hi := by decide +kernel
theorem entry14 : Price.checks (tangent 14) relaxed.hi := by decide +kernel
theorem entry15 : Price.checks (tangent 15) relaxed.hi := by decide +kernel
theorem entry16 : Price.checks (tangent 16) relaxed.hi := by decide +kernel
theorem entry17 : Price.checks (tangent 17) relaxed.hi := by decide +kernel

theorem upper (i : ℕ) (hi : i < 18) : Upper relaxed (tangent i) := by
  have h : Price.checks (tangent i) relaxed.hi := by
    interval_cases i
    · exact entry0
    · exact entry1
    · exact entry2
    · exact entry3
    · exact entry4
    · exact entry5
    · exact entry6
    · exact entry7
    · exact entry8
    · exact entry9
    · exact entry10
    · exact entry11
    · exact entry12
    · exact entry13
    · exact entry14
    · exact entry15
    · exact entry16
    · exact entry17
  have hr : Seed.Ready relaxed := by constructor <;> decide +kernel
  have hprice := Price.prices (z:=relaxed) (s:=tangent i) rfl rfl (by decide +kernel)
    (sound i hi).2.1 (sound i hi).2.2 h
  refine upper_of_prices hr hprice ?_
  intro k hk
  have h0 : 39 ≤ relaxed.lo := by decide +kernel
  exact cell_total (d:=relaxed) Peel.complete.sufficient rfl (by decide +kernel)
    (by decide +kernel) (h0.trans (mem_Icc.mp hk).1)

private theorem rescale_eq (d : Datum) (s : ℕ) :
    let z := { d with sigma := s }
    z.mean = d.mean ∧ z.F = d.F ∧ z.avg = d.avg := by
  let z := { d with sigma := s }
  have hf : z.F = d.F := by
    funext v
    rw [Datum.F,Datum.F,show z.origin = d.origin by unfold Datum.origin; rfl,
      show z.h = d.h by rfl,show z.lo = d.lo by rfl,show z.hi = d.hi by rfl]
  have hq : z.q = d.q := rfl
  refine ⟨rfl,hf,?_⟩
  change z.avg = d.avg
  funext u
  rw [Datum.avg,Datum.avg,hf,hq]

theorem unchanged : relaxed.mean = (datum 20).mean ∧
    relaxed.F = (datum 20).F ∧ relaxed.avg = (datum 20).avg :=
  rescale_eq (datum 20) 133020

theorem coarse (hw : Seed.Noise Seed.Fluctuation.Slope.relaxed) (i : ℕ) (hi : i < 18) :
    ∃ A : Finset ℕ, 3^(340-37) * shares i ≤ 1000000*A.card ∧
      ∀ y ∈ A, y < 3^340 ∧ y % 3^37 = Opening.address ∧
        Opening.toll (Calendar.Raised.Pass 0) 340 (widths i) y := by
  have hm := averaged_lower 20 (by decide) (by decide +kernel) (by decide +kernel)
    (Transport.opening_means 20 (Or.inl rfl))
  have hq : relaxed.q = 340 := rfl
  rw [← hq]
  refine projectRaised (z:=relaxed) (s:=tangent i) (w:=widths i) (p:=shares i)
    (by decide +kernel) (sound i hi).1 (upper i hi) ?_ hw ?_
  · rw [unchanged.1,unchanged.2.2,show relaxed.q = (datum 20).q by rfl]
    exact hm
  intro y hy
  rw [unchanged.2.1, Datum.F]
  exact le_of_not_ge fun hpass => hy (markRaised (u:=0) (datum 20) (by decide) (z:=y) hpass)

#print axioms sound
#print axioms upper
#print axioms coarse
end
end CollatzLocal.Narrow.DensityRoute.Port.Ladder
end
