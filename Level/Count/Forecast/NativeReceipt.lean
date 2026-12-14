module

public import Level.Count.Forecast.NativePrefix
public import Level.Count.Forecast.NativePrice
public import Level.Count.Forecast.NativeGrid

/-!
# Accounting for the selected strips

The lookup coordinate is clamped at zero because both profiles vanish on
the negative half-line. The endpoint check verifies the chosen cell.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeSeed

open Finset NativeGrid

def unit : ℕ := 3^41 * 2^74

def coord (t c r : ℕ) : ℕ :=
  32768 * ((59 * 2^68 + r) * 2^t - 2^74 * c)

def contains (D : Data) (a i : ℕ) : Prop :=
  i < size ∧ x D i * unit ≤ a ∧ a ≤ x D (i+1) * unit

instance (D : Data) (a i : ℕ) : Decidable (contains D a i) := by
  unfold contains
  infer_instance

def primitiveN (D : Data) (Y C : ℕ → ℕ) (a i : ℕ) :=
  unit * C i + (a - x D i * unit) * Y i

def paid (D : Data) (t c i k b : ℕ) : Bool :=
  let l := coord t c 1
  let r := coord t c 127
  let a := posN 41 t
  let d := negN 41 t
  let fp := primitiveN D (f D) (u D)
  let hp := primitiveN D (h D) (v D)
  decide (contains D l i ∧ contains D r k ∧
    b * 2 ^ (84+t) * denN 41 t + 3000000000 * (fp l i * a + hp r k * d) ≤
      3000000000 * (fp r k * a + hp l i * d))

def receipt (S : Seeds) (D : Data) (i : ℕ) : Bool :=
  acceptable S i && paid D (duration S i) (num S i) (start S i) (finish S i) (creditN S i)

def receipts (S : Seeds) (D : Data) (l : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => receipt S D (l+n) && receipts S D l n

def CheckedReceipts (S : Seeds) (D : Data) (l r : ℕ) :=
  ∀ i, l ≤ i → i < r → receipt S D i = true

theorem CheckedReceipts.join {S : Seeds} {D : Data} {l m r : ℕ}
    (hl : CheckedReceipts S D l m) (hr : CheckedReceipts S D m r) :
    CheckedReceipts S D l r := by
  intro i h1 h2
  rcases lt_or_ge i m with hi | hi
  · exact hl i h1 hi
  · exact hr i hi h2

theorem receipts_spec (S : Seeds) (D : Data) (l n : ℕ) (h : receipts S D l n = true) :
    CheckedReceipts S D l (l+n) := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    rw [receipts, Bool.and_eq_true] at h
    intro i hi hr
    by_cases he : i = l+n
    · rw [he]; exact h.1
    · exact ih h.2 i hi (by omega)

theorem checked_to_valid {S : Seeds} {D : Data} (h : CheckedReceipts S D 0 total) :
    Valid S where
  rows := by
    intro i hi
    have hc := h i (Nat.zero_le i) hi
    rw [receipt, Bool.and_eq_true] at hc
    exact hc.1

def tally (S : Seeds) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally S n + creditN S n

theorem tally_sum (S : Seeds) (n : ℕ) : tally S n = ∑ i ∈ range n, creditN S i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

end CollatzLocal.Narrow.NativeSeed
end
