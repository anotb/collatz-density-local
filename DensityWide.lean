module

public import DensityHead

/-!
# Remaining conductor bands through eighty million trits

A fixed radius formula from the tangent to the square root at
2025 buys a 60-bit count tail on every band. All comparisons,
including the support in the trit ring, are checked as integers.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Density

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

def cut (i : ℕ) := min 80000000 (1200 * 51^i / 50^i)
def bits (i : ℕ) := (317 * cut (i+1) + 199) / 200
def width (i : ℕ) := ((bits i + 2025) * 47 + 899) / 900

def valid (i : ℕ) :=
  let H := bits i
  let W := width i
  decide (cut i ≤ cut (i+1) ∧ 0 < H ∧ 317 * cut (i+1) ≤ 200 * H ∧
    7 * (60 + 1) * H ≤ 20 * W^2 ∧ winHi H W ≤ cut i)

def scan : ℕ → Bool
  | 0 => true
  | i+1 => valid i && scan i

def total : ℕ → ℕ
  | 0 => 0
  | i+1 => total i + wideCost (cut i) (bits i) (width i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem wide_verified :
    scan 561 = true ∧ total 561 ≤ 14 * 2^128 ∧ cut 561 = 80000000 := by decide +kernel

private theorem segment (hp : Relax.Profile) {q : ℕ} (hq : 80000000 ≤ q)
    (i : ℕ) (hi : scan i = true) :
    1200 ≤ cut i ∧ BandBound 1200 (cut i) (refDensity q)
      ((total i : ℝ) / 2^128) (i * (2 * (2 / 2^60 : ℝ))) := by
  induction i with
  | zero =>
    rw [show cut 0 = 1200 by decide +kernel, total, Nat.cast_zero, zero_div, zero_mul]
    exact ⟨le_rfl, BandBound.empty _ _⟩
  | succ i ih =>
    rw [scan, Bool.and_eq_true, valid] at hi
    simp only [decide_eq_true_eq] at hi
    obtain ⟨⟨hm, hH, hs, hw, hc⟩, hi⟩ := hi
    obtain ⟨hl, hb⟩ := ih hi
    have hn : cut (i+1) ≤ q := (min_le_left _ _).trans hq
    rw [total, Nat.cast_add, add_div, Nat.cast_succ, add_mul, one_mul]
    exact ⟨hl.trans hm, hb.join hl hm (wide_band hp hm hn hH hs hw hc)⟩

theorem wide (hp : Relax.Profile) {q : ℕ} (hq : 80000000 ≤ q) :
    BandBound 1200 80000000 (refDensity q) 14 (561 * (2 * (2 / 2^60))) := by
  obtain ⟨hs, ht, hc⟩ := wide_verified
  have hb := (segment hp hq 561 hs).2
  rw [hc, Nat.cast_ofNat] at hb
  refine hb.mono ?_ le_rfl
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast ht

#print axioms wide_verified
#print axioms wide

end CollatzLocal.Narrow.Fourth.Density
end
