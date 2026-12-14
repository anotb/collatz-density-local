module

public import Level.Count.Shift.WalshPrice

/-!
# Delayed rows from a shorter real prefix

The raw and error coefficients have 48 fractional bits. The sixteen
signed convolutions have 64 fractional bits. All use 128-bit slots.
The retained phase is enclosed at time t. Each further unmarked bit
averages adjacent coefficients of the signed convolutions.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Finset Five

structure Envelope where
  raw : ℕ
  err : ℕ
  mode : ℕ → ℕ

def digit (x i : ℕ) : ℕ := (x >>> (128 * i)) % 2 ^ 128

def depth (q u : ℕ) : ℕ := max 41 (200 * (u + q) / 317 + 1)

noncomputable section

def weight (d j : ℕ) : ℝ :=
  delayWeight d * (if 76 ≤ d then price (900 - d + j) else shortPrice (900 - d + j))

def normAt (x i : ℕ) : ℝ := (digit x i : ℝ) / 2 ^ 48

def scaleAt (x i : ℕ) : ℝ := (digit x i : ℝ) / 2 ^ 64

def angleCap (h l : ℕ) : ℝ := 44 * (h : ℝ) / (7 * 2 ^ l)

def avg (f : ℕ → ℝ) (r j : ℕ) : ℝ :=
  ∑ a ∈ range (r + 1), if a ≤ j then f (j - a) * Swap.p r a else 0

def flex (n i : ℕ) (S Q T : ℝ) : ℝ :=
  if n ≤ 287 then swing i S Q T else √(Orbit.energy i * Q)

def Invoice (e : Envelope) (q h l t r : ℕ) : Prop :=
  let m := 16 + r
  let n := t + m
  let d := depth q (t + r)
  let Y := fun i j => avg (scaleAt (e.mode i)) r j
  ∃ w S Q T : ℕ → ℝ,
    (∀ j ≤ n, weight d j ≤ w j) ∧
    (∀ i < 16, ∑ j ∈ range (n + 1), Y i j * w j ≤ S i) ∧
    (∀ i < 16, ∑ j ∈ range (n + 1), (Y i j * w j) ^ 2 ≤ Q i) ∧
    (∀ i < 16, ∀ j ≤ n, Y i j * w j ≤ T i) ∧
    (∑ i ∈ range 16, flex n i (S i) (Q i) (T i)) +
      (∑ k ∈ range (t + 1), normAt e.raw k *
        ∑ a ∈ range (m + 1), drift (angleCap h l) t m k a * w (k + a)) +
      (∑ k ∈ range (t + 1), normAt e.err k *
        ∑ a ∈ range (m + 1), Swap.p m a * w (k + a)) ≤ 0.999

end
end CollatzLocal.Narrow.Delayed.Window
end
