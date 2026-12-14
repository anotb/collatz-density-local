module

public import Level.Count.Comparison.ActiveAtoms
public import Level.Count.Comparison.ErrorExcess
public import Level.Count.Base.GateBatchDigits
public import Level.FixedTime.Schedule

/-!
# Finite conditions for the renewal and generation bounds

The schedule is an ordered list of indices into the common band table.
A band may end beyond its requested conductor interval. Shortening the
last interval preserves its spectral upper bound.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew
open Finset CollatzPosDens.Level.FixedTime ActiveEnergy

def height (c : ℕ) : ℕ := if c = 2 then 2400 else if c = 4 then 2500 else 8200

def radius (a : Atom) : ℕ := a.r - a.H / 2

def Valid (c m n N : ℕ) (I : ℕ → ℕ) : Prop :=
  0 < N ∧ (atom (I 0)).m = m ∧
    ∀ i < N,
      let a := atom (I i)
      I i < 400 ∧ a.c = c ∧ 0 < a.H ∧ a.H ≤ height c ∧ a.l ≤ a.r ∧
      a.r ≤ a.H ∧ a.r < a.m ∧ a.m < a.n ∧ a.m < n ∧
      (if i + 1 < N then a.n = (atom (I (i + 1))).m ∧ a.H ≤ (atom (I (i + 1))).H
       else n ≤ a.n) ∧
      (c = 12 → a.l = winLo a.H (radius a) ∧ a.r = winHi a.H (radius a) ∧
        16 * a.H ≤ radius a ^ 2)

noncomputable def charge (c : ℕ) (a : Atom) : ℝ :=
  if c = 12 then 1 / 2 ^ 44 else a.b / 2 ^ 48

noncomputable def after (V : ℕ → ℝ) (m n d : ℕ) : ℝ :=
  if d = 0 then 1 else min 1 ((((n - m + 319) / 320 : ℕ) : ℝ) * V (m - d))

noncomputable def hitFee (V : ℕ → ℝ) (c m n : ℕ) : ℝ :=
  ∑ d ∈ range (height c + 1), (Batch.digit (hit c) d : ℝ) / 2 ^ 48 * after V m n d

def Priced (V : ℕ → ℝ) (c m n k : ℕ) (E b : ℝ) : Prop :=
  ∃ (N : ℕ) (I : ℕ → ℕ), Valid c m n N I ∧
    (∑ i ∈ range N, ((atom (I i)).e / (2 : ℝ) ^ 60) ^ 2) ≤ E ∧
    (∑ i ∈ range N, charge c (atom (I i))) +
      lateFee k (atom (I 0)).H + hitFee V c m n ≤ b

def Ledger (V : ℕ → ℝ) : Prop :=
  (∀ s, 0 ≤ V s) ∧ 1 ≤ V 0 ∧
    ∀ s, 0 < s → V (s - 1) ≤ V s ∨
      ∃ E b, Priced V 2 s (s + 320) (67 * s / 100) E b ∧ √E / 2 + b ≤ V s

end CollatzLocal.Narrow.Renew
end
