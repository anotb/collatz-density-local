module
public import DuskSupport
public import D37DeltaIceSplit
public import D37LadderBids

/-!
# Restoring the target shares

Raise each required initial proportion before applying the header transfer.
The original slopes, widths, variance, and upper bounds remain valid.
-/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.DuskSupport
open Finset _root_.CollatzLocal.Narrow.DensityRoute.Port.Seed
open Seed.Fluctuation.Slope (relaxed)
open Ladder (widths shares tangent upper unchanged)
noncomputable section
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 12000
set_option maxRecDepth 17000

def ask (i : ℕ) : ℕ := quote (shares i)

theorem basis : ∀ i < 18, (tangent i).room 0 relaxed (widths i) (ask i) := by decide +kernel

theorem coarse (hw : Seed.Noise Seed.Fluctuation.Slope.relaxed) (i : ℕ) (hi : i < 18) :
    ∃ A : Finset ℕ, 3^(340-37) * ask i ≤ 1000000*A.card ∧
      ∀ y ∈ A, y < 3^340 ∧ y % 3^37 = Opening.address ∧
        Opening.toll (Calendar.Raised.Pass 0) 340 (widths i) y := by
  have hm := averaged_lower 20 (by decide) (by decide +kernel) (by decide +kernel)
    (Transport.opening_means 20 (Or.inl rfl))
  have hq : relaxed.q = 340 := rfl
  rw [← hq]
  refine projectRaised (z:=relaxed) (s:=tangent i) (w:=widths i) (p:=ask i)
    (by decide +kernel) (basis i hi) (upper i hi) ?_ hw ?_
  · rw [unchanged.1,unchanged.2.2,show relaxed.q = (datum 20).q by rfl]
    exact hm
  intro y hy
  rw [unchanged.2.1, Datum.F]
  exact le_of_not_ge fun hpass => hy (markRaised (u:=0) (datum 20) (by decide) (z:=y) hpass)


def Count (w : ℕ → ℕ) : Prop := ∀ i < 18, IceSplit.CoarseResult (w i) (ask i)

#print axioms basis
#print axioms coarse
end
end CollatzLocal.Narrow.DensityRoute.Port.DuskSupport
end
