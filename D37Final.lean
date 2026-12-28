module
public import D37Assembly
public import D37PruneBase
public import D37Exclude

/-! The two-clock estimate from a family of sources, a priced prefix,
the terminal word, and the estimate for visits to a clean receiver. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port

open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Gap

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {B S E : Finset ℕ} {good : ℕ → Prop}

def TerminalVisits (good : ℕ → Prop) (low high expense : ℕ) : Prop :=
  ∀ {N t : ℕ}, good (t % 3^1560) → 2^low ≤ t → t < 2^high →
    2^300000 ≤ N → Fourth.Visit expense 120 N t

theorem Complete.finish {W : ℕ → Finset BWord} {q : ℕ → BWord → BWord}
    (h : Complete good S W q) (hw : Power) (ha : Prune.Supply B S)
    (hv : TerminalVisits good 63441 63832 1959) (N : ℕ) :
    ⌊(1/2^(37547 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card := by
  have hc : clean S ∅ (3^8972) = S := by simp [clean]
  let d : DensityCarry.Data :=
    { S := S, B := ∅, W := W, q := q
      window := fun x hx => ⟨(ha.source x hx).1,(ha.source x hx).2.1,(ha.source x hx).2.2.1⟩
      narrow := by simp
      large := ha.price
      rows := by rw [hc]; exact h.offers
      visits := by
        rw [hc]
        intro M hM u hu
        exact hv (h.passes u hu) (h.offers.height u hu).1 (h.offers.height u hu).2 hM }
  exact DensityCarry.all_cutoffs hw d rfl ha.last (blocks_layout h.offers h.blocks)
    (exclude37 h.native (blocks_exclusion_marks h.offers h.blocks)) N

theorem finish (hw : Power) (ha : Prune.Supply B S)
    (hp : ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19802 6881 20410 292 55)
    (hc : Suffixes E good) (hv : TerminalVisits good 63441 63832 1959) (N : ℕ) :
    ⌊(1/2^(37547 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card := by
  obtain ⟨W,q,h⟩ := assemble hc ha.source hp
  exact h.finish hw ha hv N

#print axioms Complete.finish
#print axioms finish

end CollatzLocal.Narrow.DensityRoute.Port
end
