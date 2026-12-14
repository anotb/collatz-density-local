module

public import Level.Count.Power.PowerCache

/-!
# Two bounds on the excess of the first Walsh coefficients

The thresholds and total budgets use thousandths. Each orbit entry
has a proposed upper radius in millionths. Checking its square against
the fixed point pair leaves one extra millionth for the analytic error.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit

namespace Caps

def threshA (i : ℕ) : ℕ := if i = 0 then 10 else if i = 1 then 40 else 100
def threshB (i : ℕ) : ℕ := if i = 0 then 20 else if i = 1 then 70 else 180
def budgetA (i : ℕ) : ℕ := if i = 0 then 338 else if i = 1 then 1990 else 4120
def budgetB (i : ℕ) : ℕ := if i = 0 then 248 else if i = 1 then 1610 else 3250

def radius (R : Packed) (i j : ℕ) : ℕ :=
  (atNat (R i) (j / 256) >>> (24 * (j % 256))) % 2 ^ 24

def rootTest (T R : Packed) (i j : ℕ) : Bool :=
  decide ((atNat (resume T 3 i) j).sq ≤ (radius R i j * 100000000000000) ^ 2)

def excess (R : Packed) (i t j : ℕ) : ℕ := radius R i j + 1 - 1000 * t

def block (R : Packed) (i t b : ℕ) : ℕ :=
  acc (fun j => excess R i t (32 * b + j)) 32

def window (R : Packed) (i t b : ℕ) : ℕ :=
  acc (fun k => atNat (block R i t) ((b + k) % 512)) 10

def windowTest (R : Packed) (i b : ℕ) : Bool :=
  decide (window R i (threshA i) b ≤ 1000 * budgetA i ∧
    window R i (threshB i) b ≤ 1000 * budgetB i)

end Caps

noncomputable def floorA (i : ℕ) : ℝ := (Caps.threshA i : ℝ) / 1000
noncomputable def floorB (i : ℕ) : ℝ := (Caps.threshB i : ℝ) / 1000
noncomputable def capA (i : ℕ) : ℝ := (Caps.budgetA i : ℝ) / 1000
noncomputable def capB (i : ℕ) : ℝ := (Caps.budgetB i : ℝ) / 1000

end CollatzLocal.Narrow.Orbit
end
