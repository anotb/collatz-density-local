module
public import D37DeltaGate
public import D37DeltaBloomDoubled

/-! Apply the terminal transport on the fixed paired law used by each stage. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Spread.Shift
open Finset
open Stage Stage.Physical Stage.Physical.Clock Stage.Physical.Clock.Heat
open Decode (Correction FloorData)
set_option maxHeartbeats 5600000
set_option maxRecDepth 16000
variable {D : Correction} {V : FloorData}

theorem prepare_two (h : Decode.Packet Decode.Packed.paired D V) (a : Plan h) :
    Stage.Physical.Clock.Shift.Gate.Conditions := by
  obtain ⟨H,hH,hw⟩ := a
  intro p hp
  obtain ⟨t,ht⟩ := hw p hp
  have hm : 3 ≤ p.m := (by decide : 3 ≤ 10).trans (checks hp).precision.1
  exact ⟨t.fill h,potential H,Y Decode.Packed.paired H,Decode.Cycle.endpoint_two hm,
    ⟨same_risk _ V,eq_start H⟩,center h.pass.1 hH,⟨one h.pass.1 hH⟩,ht (fun _ he => h.safe he)⟩

#print axioms prepare_two
end CollatzLocal.Narrow.DensityRoute.Port.Spread.Shift
end

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.FinalPrice
open Finset Stage Stage.Physical.Clock.Shift.Gate
open AmberCredit (beginPrice endPrice aggregate)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2000000

theorem five {E : Finset ℕ} (hi : fraction 2091 E ≤ beginPrice)
    (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    ∃ B : Finset ℕ, fraction 8972 B ≤ endPrice ∧
      Stage.Except (Target E) B 8972 19675 6881 20410 287 55 := by
  have s := comparison h (Target E)
  have h0 : Track (Target E) 2091 0 0 0 0 0 beginPrice := ⟨E,hi,start E⟩
  have h1 := Stage.Physical.Clock.Shift.Gate.advance (p:=p1) h0 s (.inl rfl)
  have h2 := Stage.Physical.Clock.Shift.Gate.advance (p:=p2) h1 s (.inr (.inl rfl))
  have h3 := Stage.Physical.Clock.Shift.Gate.advance (p:=p3) h2 s (.inr (.inr (.inl rfl)))
  have h4 := Stage.Physical.Clock.Shift.Gate.advance (p:=p4) h3 s (.inr (.inr (.inr (.inl rfl))))
  have h5 := Stage.Physical.Clock.Shift.Gate.advance (p:=p5) h4 s (.inr (.inr (.inr (.inr rfl))))
  obtain ⟨B,hB,hg⟩ := h5
  exact ⟨B,hB.trans aggregate,hg⟩



#print axioms five
end CollatzLocal.Narrow.DensityRoute.Port.FinalPrice
end
