module
public import D37DeltaAnchor
public import D37DeltaBloomFlowerLaw
public import D37DeltaBloomJoiner
public import D37DeltaBloomBudLaw
public import D37PaceComplete

/-! Every short table starts from the previously checked coarse rows.
The fine layer combines them at the same rank and duration. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard

open _root_.CollatzLocal.Five _root_.CollatzLocal.Fold.Header
open Summit (Cell SourceCell advance first_cell stairs)
open Ladder (widths)
open Lite (Valid Coarse Advance)
set_option maxRecDepth 12288
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 500000

theorem support {T : ℕ} (geo : Slim.Geometry) (hf : Full T 50 87)
    {a : Family} (cert : Ready a Slim.ledger)
    {j : ℕ} (hj : j < a.long.initial+a.size) :
    Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (a.long.f j) := by
  let G := Long.native T (Calendar.Raised.Pass 0)
  have hc (i : ℕ) (_hi : i < 18) : Advance (SourceCell widths G i) :=
    advance (Coarse G 340 (widths i)) 340
  have hh (i : ℕ) (hi : i < 18) (j : ℕ) (hj : j ≤ Slim.ledger.top i) :
      Valid (SourceCell widths G i) (Slim.ledger.coarse i j) :=
    Slim.sheet_sound Slim.ready rfl hi (hc _ hi) (Slim.laws geo _ 340)
      (first_cell Slim.ready (Slim.entries Slim.variance hf) hi) hj
  exact run cert hh hc (fun _ _ => Bud.law _) (stairs Slim.ready.terminal G)
    (advance G 1560) (Flower.law G) hj

#print axioms support
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
