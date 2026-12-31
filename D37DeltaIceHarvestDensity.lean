module
public import D37DeltaIceMeltJoin
public import D37DeltaIcePetalLaw
public import D37DeltaIceHailResult
public import D37DeltaIceHarvestLong
public import D37DeltaIceHarvestConfirm

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000


open _root_.CollatzLocal.Fold.Header
open Summit (Cell)
theorem checks : Petal.Checks book Hail.L18.f 11564 7525 :=
  ⟨complete,bases,rows⟩

theorem result {T : ℕ} (geo : Slim.Geometry) (hf : Full T 50 87) :
    Cell (Long.native T (Calendar.Raised.Pass 0)) 1560 37 1616 1594668 := by
  have init (i : ℕ) (hi : i ≤ 11564) :
      Lite.Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (Hail.L18.f i) := by
    have q := Hail.reach (a:=Hail.family) (y:=Hail.added) geo hf rfl Hail.entries
      certified.shapes Hail.longRows (j:=i) (by change i < 1627+9938; omega)
    exact q
  have h := Petal.derive checks (Summit.advance _ 1560) (Petal.route _) init
    (j:=9125) (by decide)
  unfold Lite.Valid at h
  rw [finish.1,finish.2.1] at h
  exact Summit.advance _ _ h (Nat.le_refl _) (by decide) finish.2.2
#print axioms checks
#print axioms result
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Ice
set_option maxHeartbeats 8800000
set_option maxRecDepth 26000
set_option exponentiation.threshold 700000

theorem arrival (N : ℕ) (hN : 4 ≤ N) : N ≤ 2^38053 * CollatzInterval.D N := by
  exact settle (fee:=19534) (p:=712) MeltTransfer.charges
    (MeltCredit.opening (Harvest.result (T:=3321) Slim.profiles Short.entrance)
      (by decide) (by decide)) (by decide) (by decide) (by decide) hN

#print axioms arrival
end CollatzLocal.Narrow.DensityRoute.Port.Ice

namespace CollatzInterval
open CollatzLocal CollatzLocal.Narrow.DensityRoute.Port
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 700000

/-- A linear lower bound, with no rounding loss, starting at the first
cutoff after the empty band at three. -/
theorem density (N : ℕ) (hN : 4 ≤ N) : N ≤ 2^38053 * D N := by
  exact Ice.arrival N hN

/-- The lower bound with integer division holds at every cutoff. -/
theorem all_cutoffs (N : ℕ) : N / 2^38053 ≤ D N := by
  apply divide
  apply RidgeCount.rounded (P:=38053) (N:=N) (by decide)
  intro hN
  rw [← agrees]
  exact density N hN

/-- The K4 threshold, with the same starts and deadlines. -/
theorem k4 (N : ℕ) : N / 2^65536 ≤ D N := by
  refine (Nat.div_le_div_left ?_ (Nat.two_pow_pos 38053)).trans (all_cutoffs N)
  exact Nat.pow_le_pow_right (by decide) (by decide)

#print axioms density
#print axioms all_cutoffs
#print axioms k4
end CollatzInterval

namespace CollatzLocal
open Finset CollatzPosDens

/-- The same estimate with the ordinary and accelerated tests. -/
theorem localized_density (N : ℕ) :
    ⌊(1 / 2 ^ (38053 : ℕ) : ℚ) * N⌋₊ ≤
    #{x ∈ range N | N < 3*x ∧ Odd x ∧
      ReachWithin collatz 1 x ⌊(10.42818 : ℝ) * Real.log x⌋₊ ∧
      ReachWithin collatzAccel 1 x ⌊(3.47606 : ℝ) * Real.log x⌋₊} :=
  Narrow.DensityRoute.Port.RidgeCount.rounded (P:=38053) (N:=N) (by decide)
    (fun h => by rw [← CollatzInterval.agrees]; exact CollatzInterval.density N h)

#print axioms localized_density
end CollatzLocal
end
