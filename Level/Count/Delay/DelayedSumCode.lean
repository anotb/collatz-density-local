module

public import Level.Count.Delay.DelayedSumRates
public import Level.Count.Delay.DelayedWindow
public import Level.Count.Power.PowerJets

/-!
# Positive cost checks for an angular interval

The prefix coefficients and error use 48 fractional bits. Each of the
sixteen modes uses 64. The price has 32 bits after the binary point.
The peak and cost witnesses occupy 56-bit fields with 48 fractional bits.
The common depth factor is restored only at the final comparison.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window.Audit
open Five Orbit Diagonal

def bin (m : ℕ) := blur 1 (2 ^ 48) m

/-- Strict cumulative binomial mass in all positions. -/
def cum (m : ℕ) := ((bin m * copies B (m + 1)) <<< 128) % B ^ (m + 1)

def slope (h l t k : ℕ) := raise (l + t) ((2 ^ 40 * 44 * h * 3 ^ k + 6) / 7)

/-- For a large angle it is sufficient to charge twice the mass everywhere. -/
def part (h l t m k : ℕ) :=
  let z := slope h l t k
  if 2 ^ 50 ≤ z then 2 * bin m
  else smaller (m + 1) (2 * bin m) (up (m + 1) 40 (z * cum m))

def block (e : Envelope) (h l t m k : ℕ) :=
  slot e.raw k * part h l t m k + slot e.err k * bin m

def losses (e : Envelope) (h l t m : ℕ) :=
  up (t + m + 1) 40 (acc (fun k => block e h l t m k <<< (128 * k)) (t + 1))

def peak (z i : ℕ) := (z >>> (112 * i)) % 2 ^ 56

def score (z i : ℕ) := (z >>> (112 * i + 56)) % 2 ^ 56

def quote (cert r : ℕ) := (cert >>> (1792 * r)) % 2 ^ 1792

def upper (n i s v p : ℕ) : Prop :=
  eNum i * s * p ≤ 1000 * v ^ 2 * 2 ^ 48 ∨
    n ≤ 287 ∧ i < 3 ∧
    (Caps.threshA i * s + Caps.budgetA i * p * 2 ^ 48 ≤ 1000 * v * 2 ^ 48 ∨
     Caps.threshB i * s + Caps.budgetB i * p * 2 ^ 48 ≤ 1000 * v * 2 ^ 48)

instance (n i s v p : ℕ) : Decidable (upper n i s v p) := by
  unfold upper
  infer_instance

def lane (e : Envelope) (t r d z i : ℕ) : Bool :=
  let n := t + (16 + r)
  let f := blur (t + 17) (e.mode i) r
  let bound := peak z i * limits d n
  decide (maximum 128 (n + 1) (2 ^ 16 * f) bound = bound ∧
    upper n i (cost d f) (score z i) (peak z i))

def total (e : Envelope) (h l t r d z : ℕ) :=
  2 ^ 40 * acc (score z) 16 + cost d (losses e h l t (16 + r))

def test (e : Envelope) (q h l t cert r : ℕ) : Bool :=
  let d := depth q (t + r)
  let n := t + (16 + r)
  let z := quote cert r
  decide (n ≤ 315 ∧ d ≤ 250 ∧ (76 ≤ d ∨ 900 - d + n ≤ 1000)) &&
  Swap.checkRange (lane e t r d z) 0 16 &&
  decide (1000 * unmarkedNum (d + 9) * total e h l t r d z ≤
    999 * unmarkedDen (d + 9) * 2 ^ 88)

def passes (e : Envelope) (q h l t R cert : ℕ) : Bool :=
  fits 52 (t + 1) e.raw && fits 52 (t + 1) e.err &&
  Swap.checkRange (fun i => fits 68 (t + 17) (e.mode i)) 0 16 &&
  Swap.checkRange (test e q h l t cert) 0 (R + 1)

end CollatzLocal.Narrow.Delayed.Window.Audit
end
