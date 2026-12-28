module

public import D37SeedCap

/-! The three exact pairs of binomial bounds. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Price
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192

set_option maxHeartbeats 12000000 in
theorem at50 : checks (coarseBid 50) (datum (bid 50).row).hi := by decide +kernel
set_option maxHeartbeats 12000000 in
theorem at53 : checks (coarseBid 53) (datum (bid 53).row).hi := by decide +kernel
set_option maxHeartbeats 12000000 in
theorem at61 : checks (coarseBid 61) (datum (bid 61).row).hi := by decide +kernel

theorem lite : LitePrices := by
  intro i hi
  rcases hi with h|h|h
  · rw [h]
    exact prices rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) at50
  · rw [h]
    exact prices rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) at53
  rw [h]
  exact prices rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) at61

theorem three (ht : TrioRows) (h : ShortMask) : Three Calendar.Pass :=
  short_three ht h lite

#print axioms at50
#print axioms at53
#print axioms at61
#print axioms lite
#print axioms three

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Price
end
