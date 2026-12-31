module
public import D37DeltaIceSnowSetup
public import D37DeltaIceSplit

/-! The largest required share selects one of four common schedules.
A failed threshold covers all the improved earlier entries at once. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Snow
open IceSplit
open Ladder (widths shares tangent)
open Seed.Fluctuation.Slope (relaxed)
set_option maxHeartbeats 18000000
set_option maxRecDepth 17000
set_option exponentiation.threshold 12000

def Count (w : ℕ → ℕ) : Prop :=
  ∀ i < 18, CoarseResult (w i) (shares i)

private theorem lower {w p q : ℕ} (h : CoarseResult w q) (hp : p ≤ q) :
    CoarseResult w p := by
  obtain ⟨A,ha,hA⟩ := h
  exact ⟨A,(Nat.mul_le_mul_left _ hp).trans ha,hA⟩

private def row (w : ℕ → ℕ) (v u i : ℕ) : Prop :=
  w i = widths i ∨ (w i = u ∧ shares i ≤ shares 17) ∨
    (0 < v ∧ room (tangent i) (w i) (shares i) v (shares 17))

private instance (w : ℕ → ℕ) (v u i : ℕ) : Decidable (row w v u i) := by
  unfold row
  infer_instance

private theorem useRows {w : ℕ → ℕ} {v u : ℕ} (hw : Seed.Noise relaxed)
    (prev : 0 < v → ¬CoarseResult v (shares 17))
    (hit : CoarseResult u (shares 17))
    (rows : ∀ i < 18, row w v u i) : Count w := by
  intro i hi
  rcases rows i hi with same | ⟨eq,le⟩ | ⟨pos,hn⟩
  · rw [same]
    exact Ladder.coarse hw i hi
  · rw [eq]
    exact lower hit le
  · exact (eitherOffer hw hi hn).resolve_right (prev pos)

theorem offers (hw : Seed.Noise relaxed) :
    Count w0 ∨ Count w1 ∨ Count w2 ∨ Count w3 := by
  by_cases h11 : CoarseResult 11 (shares 17)
  · exact Or.inl (useRows (v:=0) hw (by omega) h11 (by decide +kernel))
  right
  by_cases h18 : CoarseResult 18 (shares 17)
  · exact Or.inl (useRows (v:=11) hw (fun _ => h11) h18 (by decide +kernel))
  right
  by_cases h35 : CoarseResult 35 (shares 17)
  · exact Or.inl (useRows (v:=18) hw (fun _ => h18) h35 (by decide +kernel))
  right
  exact useRows (v:=35) (u:=widths 17) hw (fun _ => h35)
    (Ladder.coarse hw 17 (by decide)) (by decide +kernel)

#print axioms offers
end CollatzLocal.Narrow.DensityRoute.Port.Snow
end
