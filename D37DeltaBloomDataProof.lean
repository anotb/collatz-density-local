module
public import D37DeltaBloomHeights
public import D37DeltaBloomSet00Ready
public import D37DeltaBloomSet01Ready
public import D37DeltaBloomSet02Ready
public import D37DeltaBloomSet03Ready
public import D37DeltaBloomSet04Ready
public import D37DeltaBloomSet05Ready
public import D37DeltaBloomSet06Ready
public import D37DeltaBloomSet07Ready
public import D37DeltaBloomSet08Ready
public import D37DeltaBloomSet09Ready
public import D37DeltaBloomSet10Ready
public import D37DeltaBloomSet11Ready
public import D37DeltaBloomSet12Ready
public import D37DeltaBloomSet13Ready
public import D37DeltaBloomSet14Ready
public import D37DeltaBloomSet15Ready
public import D37DeltaBloomSet16Ready
public import D37DeltaBloomSet17Ready
public import D37DeltaBloomSet18Ready

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem rootsReady : ∀ i < 18, (series.short i).Ready (Slim.ledger.coarse i) (Slim.ledger.top i) := by
  intro i h
  have hcase : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact q00Ready
  · exact q01Ready
  · exact q02Ready
  · exact q03Ready
  · exact q04Ready
  · exact q05Ready
  · exact q06Ready
  · exact q07Ready
  · exact q08Ready
  · exact q09Ready
  · exact q10Ready
  · exact q11Ready
  · exact q12Ready
  · exact q13Ready
  · exact q14Ready
  · exact q15Ready
  · exact q16Ready
  · exact q17Ready

theorem certified : Ready series Slim.ledger :=
  ⟨rootsReady,launchReady,longSound,q18Rows⟩

theorem terminal : Lite.K (series.long.f 7869) = 37 ∧ Lite.B (series.long.f 7869) = 1784 ∧
    1603186 ≤ Lite.D (series.long.f 7869) := by decide +kernel

theorem result {P : Nat → Nat → Nat → Prop} {C : Nat → Nat → Nat → Nat → Prop}
    (start : ∀ i<18, ∀ j ≤ Slim.ledger.top i, Lite.Valid (C i) (Slim.ledger.coarse i j))
    (up : ∀ i<18, Lite.Advance (C i)) (small : ∀ i<18, Bud.Law (C i))
    (stair : Ladder.Stair Ladder.widths 18 C P) (adv : Lite.Advance P) (law : Flower.Law P) :
    P 37 1784 1603186 := by
  have h := run certified start up small stair adv law (j:=7869) (by decide)
  unfold Lite.Valid at h
  rw [terminal.1,terminal.2.1] at h
  exact adv h (Nat.le_refl 37) (by omega) terminal.2.2

#print axioms certified
#print axioms result

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
