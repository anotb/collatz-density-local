module

public import Level.Count.Main.Finish
public import Level.Count.Tree.TreeNewCertificate
public import Level.Count.Arc.ArcDepthTen
public import Level.Count.Power.PowerSeeds

/-!
# Three finite transform estimates suffice for the shorter count

The integer tree table and the first arc levels are checked in this import.
The transform hypotheses are listed in the statement.
-/

@[expose] public section
namespace CollatzLocal.Narrow

theorem count_from_three (hp : PowerTile.Early) (ha : ArcInteger.HighCover)
    (hd : PacketDiscount.Difficult 525) (N : ℕ) :
    ⌊(1 / 2 ^ (415241 : ℕ) : ℚ) * N⌋₊ ≤ (Five.clockBand N).card :=
  count_from_checks NewTree.certificate hp ArcInteger.Low.low_checked ha hd N

end CollatzLocal.Narrow
end
