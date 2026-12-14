module

public import Level.Count.Selection.ProfilePotential
public import Level.Count.Lift.LiftReplay
public import Level.Count.Shift.ShiftScale

/-!
# What an allocation certificate supplies to the word construction

All groups are numbered from 1. The common high window is separate
from the optional suffix of the low window. Capacities and debits are
in thousandths of a mark.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open LiftReplay

def lowTotal (p : Profile) := p.mult 1 + p.mult 2 + p.mult 3
def highWidth (p : Profile) := if p.wide = 0 then 64 else 192
def lowWidth (p : Profile) := p.width - highWidth p
def ordinary (p : Profile) := if p.wide = 0 then 8 else 14
def highMax (p : Profile) := if p.wide = 0 then 6 else 8
def highCount (p : Profile) (j : ℕ) := p.short - 2 + j

def upperRadius (p : Profile) (j : ℕ) :=
  let n := highCount p j
  if p.wide = 0 then radius n 4
  else max (radius n 6) (radius (min n 2) 7 + radius (n-2) 6)

def prefixTotal (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => prefixTotal f i + f (i+1)

/-- x i is the last position of the prefix through i, measured as a
length. keep i counts rows still assigned to that prefix group. -/
structure Layout where
  groups : ℕ
  cap : ℕ
  x : ℕ → ℕ
  keep : ℕ → ℕ

def Layout.suffix (a : Layout) :=
  if a.cap = 10 then 520 else if a.cap = 17 then 710 else if a.cap = 18 then 1325 else 0

structure Regular (p : Profile) : Prop where
  wide : p.wide ≤ 1
  width : highWidth p < p.width
  small : lowWidth p ≤ 9000
  short : p.short = 3 ∨ p.short = 4
  total : lowTotal p ≤ if p.wide = 0 then 18 else 12
  fourth : p.mult 4 = 0
  count : 0 < lowTotal p
  lag_zero : p.lag 0 = 0
  lag_bound : ∀ i, p.lag i ≤ 127
  shift : 0 < p.shift

structure Fits (p : Profile) (j : ℕ) (a : Layout) : Prop where
  groups : 1 ≤ a.groups ∧ a.groups ≤ 3
  cap : a.cap = 0 ∨ (p.wide = 0 ∧ a.cap = 10) ∨ (p.wide = 1 ∧ (a.cap = 17 ∨ a.cap = 18))
  start : a.x 0 = 0
  finish : a.x a.groups + a.suffix = lowWidth p
  total : prefixTotal a.keep a.groups + j = lowTotal p
  group : ∀ i, 1 ≤ i → i ≤ a.groups →
    a.x (i-1) < a.x i ∧ a.keep i ≤ p.mult i ∧
      lowWidth p - a.x (i-1) ≤ 107 * p.lag i

/-- late i of the rows use the ordinary capacity, the rest use the
larger capacity up to the end of the prefix. -/
def Layout.budget (a : Layout) (p : Profile) (late : ℕ → ℕ) (i : ℕ) :=
  prefixTotal (fun k => radius (late k) (ordinary p) + radius (a.keep k - late k) a.cap) i

def Layout.reserve (a : Layout) (p : Profile) (late : ℕ → ℕ) :=
  prefixTotal (fun k => radius (late k) (ordinary p)) a.groups

def Layout.ordered (a : Layout) (late : ℕ → ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ a.groups → late i ≤ a.keep i) ∧
    ∀ i j, 1 ≤ i → i < j → j ≤ a.groups → 0 < late i → late j = a.keep j

def Plain (p : Profile) (a : Layout) (u : ℝ) : Prop :=
  a.cap = 0 ∧ ∀ i, 1 ≤ i → i ≤ a.groups →
    500 * u * Real.sqrt (↑(a.x i + 23 * i) : ℝ) + ↑(1414 * (i-1) : ℕ) ≤
      (prefixTotal (fun k => radius (a.keep k) (ordinary p)) i : ℝ)

def Angled (p : Profile) (a : Layout) (u : ℝ) : Prop :=
  a.cap ≠ 0 ∧ ∀ b v : ℝ, 0 ≤ b → 0 ≤ v → b ^ 2 + v ^ 2 ≤ u ^ 2 →
    ∃ late : ℕ → ℕ,
      let y := 500 * v * Real.sqrt (↑(a.suffix + 23) : ℝ)
      a.ordered late ∧ y ≤ (a.reserve p late : ℝ) ∧
      ∀ i, 1 ≤ i → i ≤ a.groups →
        500 * b * Real.sqrt (↑(a.x i + 23 * i) : ℝ) +
          (if i = a.groups then y else 0) + ↑(1414 * i : ℕ) ≤ (a.budget p late i : ℝ)

def Lower (p : Profile) (j : ℕ) (u : ℝ) : Prop :=
  u = 0 ∨ ∃ a : Layout, Fits p j a ∧ (Plain p a u ∨ Angled p a u)

structure Geometry (p : Profile) : Prop where
  regular : Regular p
  directions : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ 2 + v ^ 2 ≤ ((p.shift : ℝ) / 512) ^ 2 →
    ∃ j : ℕ, j ≤ lowTotal p ∧ highCount p j ≤ highMax p ∧ Lower p j u ∧
      1000 * v * sigma (highWidth p) ≤ (upperRadius p j : ℝ)

end CollatzLocal.Narrow.Gauss
end
