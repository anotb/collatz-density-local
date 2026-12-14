module

public import Level.Count.Shift.WalshCapsBound
public import Level.Count.Shift.WalshCapsZero
public import Level.Count.Shift.WalshCapsOne
public import Level.Count.Shift.WalshCapsTwo
public import Level.Count.Shift.WalshCapsWindows
public import Level.Count.Power.PowerSigned

/-!
# Local Walsh bounds for the two thresholds at length 288

An odd argument determines a shift of the checked orbit up to complex
conjugation. The same radius certificates work at both thresholds.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit
open Caps Finset Five.Kraw

private theorem rows_valid : RangeTests (rowTest rowData) 2048 :=
  RangeTests.three signed0 signed1 signed2

private theorem radii_valid : RangeTests (rootTest rowData radii) 16384 :=
  RangeTests.three roots0 roots1 roots2

private theorem windows_valid (i : ℕ) (hi : i < 3) (k : ℕ) (hk : k < 512) :
    window radii i (threshA i) k ≤ 1000 * budgetA i ∧
    window radii i (threshB i) k ≤ 1000 * budgetB i := by
  have h : RangeTests (windowTest radii) 512 := RangeTests.three windows0 windows1 windows2
  exact of_decide_eq_true (h i hi k (Nat.zero_le _) hk)

theorem localAbs (i : ℕ) (hi : i < 3) {b : ZMod (2 ^ 16)} (hb : IsUnit b) :
    ∑ j ∈ range 288, max 0 (‖U 15 i (b * 3 ^ j)‖ - floorA i) ≤ capA i :=
  Caps.bound rows_valid radii_valid hi hb (t := threshA i) (c := budgetA i)
    fun k hk => (windows_valid i hi k hk).1

theorem localAbsB (i : ℕ) (hi : i < 3) {b : ZMod (2 ^ 16)} (hb : IsUnit b) :
    ∑ j ∈ range 288, max 0 (‖U 15 i (b * 3 ^ j)‖ - floorB i) ≤ capB i :=
  Caps.bound rows_valid radii_valid hi hb (t := threshB i) (c := budgetB i)
    fun k hk => (windows_valid i hi k hk).2

end CollatzLocal.Narrow.Orbit
end
