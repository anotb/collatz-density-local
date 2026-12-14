module

public import Level.Count.Forecast.SuffixCheck
public import Level.Count.Arc.ArcVector

/-!
# Packed upper tests for 271 consecutive shifts

Pack the proposed caps in fields of the same width as the product.
If both the product slice and its complement in the packed caps have
clear top bits, their sum is free of carries.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Suffix.Vector
open Orbit Five.Swap

def mask := 2 ^ (width - 1) * Diagonal.copies (2 ^ width) 271

def build (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => build f j + ((f (650 + j) % 2 ^ width) <<< (width * j))

def slice (z off : ℕ) := (z >>> (width * off)) % 2 ^ (width * 271)

def fits (z off : ℕ) (f : ℕ → ℕ) : Bool :=
  let p := slice z off
  let u := build f 271
  decide (p ≤ u ∧ (p &&& mask) = 0 ∧ ((u - p) &&& mask) = 0)

def test (z : ℕ) (g : ℕ → ℕ) (n M pos : ℕ) (f : ℕ → ℕ) :=
  fits (reverseRow g n * z) (n + (offset M 650 + pos)) f

/-- The two-bit tag selects the square test, the first cap, or the second cap. -/
def tag (m y : ℕ) := (m >>> (2 * (y - 650))) % 4

def high (M i m z y : ℕ) : ℕ :=
  if tag m y = 0 then 1000 * (extract z y) ^ 2 * 2 ^ (2 * M + 32) / eNum i
  else 2 ^ 1339

def linear (M i m z : ℕ) (p : ℕ → ℕ) (y : ℕ) : ℕ :=
  let d := tag m y
  let a := if d = 1 then Caps.threshA i else Caps.threshB i
  let b := if d = 1 then Caps.budgetA i else Caps.budgetB i
  if d = 0 then 2 ^ 1339
  else (1000 * extract z y * 2 ^ (M + 16) - b * (peak p y * 2 ^ M)) / a

def price (M i m z : ℕ) (p : ℕ → ℕ) (y : ℕ) : Bool :=
  let v := extract z y
  let q := high M i m z y
  let s := linear M i m z p y
  decide (eNum i * q ≤ 1000 * v ^ 2 * 2 ^ (2 * M + 32) ∨
    i < 3 ∧
    (Caps.threshA i * s + Caps.budgetA i * (peak p y * 2 ^ M) ≤ 1000 * v * 2 ^ (M + 16) ∨
     Caps.threshB i * s + Caps.budgetB i * (peak p y * 2 ^ M) ≤ 1000 * v * 2 ^ (M + 16)))

def degree (M i m : ℕ) (r : Record) : Bool :=
  decide (safe (square M i) (span M)) &&
  (if i < 3 then maxCheck M i (r.peak i) &&
    test prices (coeff M i) (span M) M (low M) (linear M i m (r.lane i) (r.peak i))
   else true) &&
  test squares (square M i) (span M) M (low M) (high M i m (r.lane i)) &&
  checkRange (price M i m (r.lane i) (r.peak i)) 650 271

def total (M : ℕ) (r : Record) : Bool :=
  decide (safe (outside M) M ∧ safe (moment M) (span M)) &&
  test prices (outside M) M M 0 (fun y => extract r.tail y * 2 ^ (M + 16)) &&
  test prices (moment M) (span M) M (low M)
    (fun y => drift M (offset M y) * 2 ^ (M + 16)) &&
  checkRange (fun y => decide (acc (fun i => extract (r.lane i) y) 16 + extract r.tail y
    ≤ base M (offset M y))) 650 271

def Valid (M : ℕ) (r : Record) (tags : ℕ → ℕ) : Prop :=
  (∀ i < 16, degree M i (tags i) r = true) ∧ total M r = true

end CollatzLocal.Narrow.Suffix.Vector
end
