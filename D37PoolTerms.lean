module
public import D37PoolDefs
public import D37PoolCoeffs

/-! The constant and linear term of each bound on the averaged window transform. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Five _root_.CollatzLocal.Narrow.Slide

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000

def Quotes : Prop :=
  ∀ {r a i : ℕ} {x : Z}, ArcCover → r < 20 →
    mesh r < a → a ≤ mesh (r+1) → IsUnit x → i ∈ Twice.slots r →
    10^10 * ‖Hulls.joint (616+stop (r+1)) a x i‖ ≤
      (PoolRaw.U r (PremiumRaw.start r+1-i):ℝ) +
      (PoolRaw.V r (PremiumRaw.start r+1-i):ℝ) * Twice.part x a r i

#print axioms Quotes
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
