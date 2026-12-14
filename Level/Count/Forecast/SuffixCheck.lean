module

public import Level.Count.Forecast.SuffixRates
public import Level.Count.Forecast.SuffixPrice

/-!
# Integer checks for a suffix

In each Walsh degree the square estimate is tested first. For the
first three degrees one may use either bound on the excess above a
constant instead. All right sides include the appropriate scale factors.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Suffix
open Orbit Five.Swap

def low (M : ℕ) := M / 2 - 143
def span (M : ℕ) := (if M ≤ 118 then M else min (low M + 287) (64 * M / 100)) - low M
def offset (M y : ℕ) := y - M / 2
def extract (z y : ℕ) := (z >>> (96 * (y - 650))) % 2 ^ 96

def choose (M j : ℕ) := (signed M 0 j).natAbs
def outside (M j : ℕ) :=
  if low M ≤ j ∧ j ≤ low M + span M then 0 else choose M j
def moment (M j : ℕ) := acc (choose M) (low M + j)
def coeff (M i j : ℕ) := (signed M (i + 1) (low M + j)).natAbs
def square (M i j : ℕ) := coeff M i j ^ 2

def safe (f : ℕ → ℕ) (n : ℕ) : Prop := acc f (n + 1) * 2 ^ 192 < 2 ^ width
instance (f : ℕ → ℕ) (n : ℕ) : Decidable (safe f n) := by unfold safe; infer_instance

structure Record where
  tail : ℕ
  lane : ℕ → ℕ
  peak : ℕ → ℕ → ℕ

def anchor (M i endpt y v : ℕ) : Prop :=
  let t := offset M y + low M
  t ≤ endpt → endpt ≤ t + span M →
    coeff M i (endpt - t) * weight endpt ≤ v * 2 ^ M

instance (M i e y v : ℕ) : Decidable (anchor M i e y v) := by
  unfold anchor
  infer_instance

def backCheck (M i endpt r z y : ℕ) : Bool :=
  decide (anchor M i endpt y (extract z y) ∧
    (y < 1042 → 2000 * extract z (y + 1) ≤ r * extract z y))

def frontCheck (M i z y : ℕ) : Bool :=
  decide (anchor M i 900 y (extract z y) ∧
    (650 < y → 2037 * extract z (y - 1) ≤ 2000 * extract z y))

def maxCheck (M i : ℕ) (p : ℕ → ℕ) : Bool :=
  checkRange (backCheck M i 824 2037 (p 0)) 650 393 &&
  checkRange (backCheck M i 894 2139 (p 1)) 650 393 &&
  checkRange (backCheck M i 899 2492 (p 2)) 650 393 &&
  checkRange (frontCheck M i (p 3)) 650 271

def peak (p : ℕ → ℕ) (y : ℕ) : ℕ :=
  max (max (extract (p 0) y) (extract (p 1) y))
    (max (extract (p 2) y) (extract (p 3) y))

def first (M i y : ℕ) := corr prices (coeff M i) (span M) (offset M y + low M)
def second (M i y : ℕ) := corr squares (square M i) (span M) (offset M y + low M)

def upper (M i y v : ℕ) (p : ℕ → ℕ) : Prop :=
  eNum i * second M i y ≤ 1000 * v ^ 2 * 2 ^ (2 * M + 32) ∨
    i < 3 ∧
    (Caps.threshA i * first M i y + Caps.budgetA i * (peak p y * 2 ^ M)
      ≤ 1000 * v * 2 ^ (M + 16) ∨
     Caps.threshB i * first M i y + Caps.budgetB i * (peak p y * 2 ^ M)
      ≤ 1000 * v * 2 ^ (M + 16))

instance (M i y v : ℕ) (p : ℕ → ℕ) : Decidable (upper M i y v p) := by
  unfold upper
  infer_instance

def laneCheck (M i : ℕ) (r : Record) : Bool :=
  decide (safe (square M i) (span M)) &&
    (if i < 3 then maxCheck M i (r.peak i) else true) &&
    checkRange (fun y => decide (upper M i y (extract (r.lane i) y) (r.peak i))) 650 271

def totalCheck (M : ℕ) (r : Record) (y : ℕ) : Bool :=
  let x := offset M y
  decide (corr prices (outside M) M x ≤ extract r.tail y * 2 ^ (M + 16) ∧
    corr prices (moment M) (span M) (x + low M) ≤ drift M x * 2 ^ (M + 16) ∧
    acc (fun i => extract (r.lane i) y) 16 + extract r.tail y ≤ base M x)

def endCheck (M : ℕ) (r : Record) : Bool :=
  decide (safe (outside M) M ∧ safe (moment M) (span M)) &&
    checkRange (totalCheck M r) 650 271

def valid (M : ℕ) (r : Record) : Prop :=
  (∀ i < 16, laneCheck M i r = true) ∧ endCheck M r = true

structure Geometry (M : ℕ) : Prop where
  min : 16 ≤ M
  max : M ≤ 532
  length : span M ≤ 287
  last : low M + span M ≤ M
  left : M / 2 ≤ low M + 143
  right : low M + span M ≤ M / 2 + 144

theorem geometry {M : ℕ} (hm : Supported M) : Geometry M := by
  unfold Supported at hm
  have h0 : low M = M / 2 - 143 := rfl
  have h1 : span M =
      (if M ≤ 118 then M else min (low M + 287) (64 * M / 100)) - low M := rfl
  split_ifs at h1 <;> constructor <;> omega

end CollatzLocal.Narrow.Suffix
end
