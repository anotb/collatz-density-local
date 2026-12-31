module
public import D37DeltaIceSnowLaw
public import D37DeltaIceSplitStack
public import D37DeltaIceSnowStart
public import D37DeltaIceSnowLong

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Snow
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000


open _root_.CollatzLocal.Fold.Header
open Lite (Valid)
open Summit (Cell)
variable {T : ℕ}

theorem low : ∀ i < 18, Frost.layer block i := by
  intro i h
  have hcase : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨shortSound,Frost.L00Ancestors,Frost.L00Proof,by decide⟩
  · exact ⟨shortSound,Frost.L01Ancestors,Frost.L01Proof,by decide⟩
  · exact ⟨shortSound,Frost.L02Ancestors,Frost.L02Proof,by decide⟩
  · exact ⟨shortSound,Frost.L03Ancestors,Frost.L03Proof,by decide⟩
  · exact ⟨shortSound,Frost.L04Ancestors,Frost.L04Proof,by decide⟩
  · exact ⟨shortSound,Frost.L05Ancestors,Frost.L05Proof,by decide⟩
  · exact ⟨shortSound,Frost.L06Ancestors,Frost.L06Proof,by decide⟩
  · exact ⟨shortSound,Frost.L07Ancestors,Frost.L07Proof,by decide⟩
  · exact ⟨shortSound,Frost.L08Ancestors,Frost.L08Proof,by decide⟩
  · exact ⟨shortSound,Frost.L09Ancestors,Frost.L09Proof,by decide⟩
  · exact ⟨shortSound,Frost.L10Ancestors,Frost.L10Proof,by decide⟩
  · exact ⟨shortSound,Frost.L11Ancestors,Frost.L11Proof,by decide⟩
  · exact ⟨shortSound,Frost.L12Ancestors,Frost.L12Proof,by decide⟩
  · exact ⟨shortSound,Frost.L13Ancestors,Frost.L13Proof,by decide⟩
  · exact ⟨shortSound,Frost.L14Ancestors,Frost.L14Proof,by decide⟩
  · exact ⟨shortSound,Frost.L15Ancestors,Frost.L15Proof,by decide⟩
  · exact ⟨shortSound,Frost.L16Ancestors,Frost.L16Proof,by decide⟩
  · exact ⟨shortSound,Frost.L17Ancestors,Frost.L17Proof,by decide⟩

theorem choose (hf : Full T 50 87) : ∃ w, Pick w ∧ Ladder.Entry w Ladder.shares 18
    (Long.native T (Calendar.Raised.Pass 0)) := by
  have a : ∃ w, Pick w ∧ Count w := by
    rcases offers Slim.variance with h|h|h|h
    · exact ⟨w0,.inl rfl,h⟩
    · exact ⟨w1,.inr (.inl rfl),h⟩
    · exact ⟨w2,.inr (.inr (.inl rfl)),h⟩
    · exact ⟨w3,.inr (.inr (.inr rfl)),h⟩
  obtain ⟨w,hw,h⟩ := a
  refine ⟨w,hw,?_⟩
  intro i hi d hd
  obtain ⟨A,hr,hu⟩ := h i hi
  exact Long.transfer_rate (q:=340) (w:=w i) hf (by decide) (by decide) d hd hr hu

theorem result (geo : Slim.Geometry) (hf : Full T 50 87) :
    Cell (Long.native T (Calendar.Raised.Pass 0)) 1560 37 1688 1604529 := by
  obtain ⟨w,hw,hc⟩ := choose hf
  have h := reach (f:=block) (a:=family) geo hw hc low rfl entries
    certified.shapes longRows (j:=11862) (by decide)
  change Lite.Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (L18.f 11862) at h
  unfold Lite.Valid at h
  rw [finish.1,finish.2.1] at h
  exact Summit.advance _ _ h (Nat.le_refl _) (by decide) finish.2.2

#print axioms choose
#print axioms result
end CollatzLocal.Narrow.DensityRoute.Port.Snow
end
