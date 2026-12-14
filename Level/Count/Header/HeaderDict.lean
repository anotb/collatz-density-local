module

public import Level.Count.Header.HeaderDictCycle
public import Level.Count.Header.HeaderDictPairs

/-!
# Two correction rows at thirteen odd inversions

The first ten positions of the calculation use the same pair of lists
for the whole carry interval. The three additional marks are at larger
exponents and do not depend on the requested carry.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header
open CollatzPosDens.Level.FixedTime

namespace Dict

variable {d r v b D e i j k c : ℕ}

private theorem empty_num (n : ℕ) : numerator (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, numerator, ih]

private theorem empty_ones (n : ℕ) : List.count true (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.count_cons_of_ne (by decide : false ≠ true), ih]

theorem Exact.pad (h : Exact d r v) (hd : d ≤ D) : Exact D r v := by
  obtain ⟨w, hl, hr, hv⟩ := h
  refine ⟨List.replicate (D - d) false ++ w, ?_, ?_, ?_⟩
  · simpa [hl] using Nat.sub_add_cancel hd
  · simpa [ones, empty_ones] using hr
  · simpa [Joined.append_value, empty_num, ones, empty_ones] using hv

theorem Exact.shift (h : Exact d r v) (n : ℕ) : Exact (d + n) r (2 ^ n * v) := by
  obtain ⟨w, hl, hr, hv⟩ := h
  refine ⟨w ++ List.replicate n false, by simp [hl], ?_, ?_⟩
  · simpa [ones, empty_ones] using hr
  · rw [Joined.append_value, empty_num, List.length_replicate, mul_zero, add_zero, hv]

theorem Exact.front (h : Exact d r v) (hd : d ≤ b) (hb : b < D) :
    Exact D (r + 1) (2 ^ b + 3 * v) := by
  obtain ⟨w, hl, hr, hv⟩ := h.pad hd
  apply Exact.pad (d := b + 1) _ hb
  exact ⟨true :: w, by simp [hl], by simpa [ones] using hr,
    by rw [numerator, hl, hv]⟩

theorem Entry.full (h : Entry c v) (hk : 36 ≤ k) (hj : k < j) (hi : j < i) (he : i ≤ e) :
    Exact (64 + e) 13 (2 ^ 63 * (top i j k + 27 * c + 3 ^ 14 * v)) := by
  have h₁ := Exact.front h hk hj
  have h₂ := h₁.front (le_refl _) hi
  have h₃ := h₂.front (le_refl _) (Nat.lt_succ_of_le he)
  have h₄ := h₃.shift 63
  rw [show e + 1 + 63 = 64 + e by omega] at h₄
  have hv : 2 ^ i + 3 * (2 ^ j + 3 * (2 ^ k + 3 * (c + 3 ^ 11 * v))) =
      top i j k + 27 * c + 3 ^ 14 * v := by unfold top; ring
  rw [hv] at h₄
  exact h₄

private theorem lift_congr {z y a : ℕ}
    (h : 2 ^ (e + 1) * z ≡ a + 2 * 3 ^ 13 * y [MOD 3 ^ 14]) (v : ℕ) :
    2 ^ 63 * (a + 3 ^ 14 * v) + 2 ^ 64 * 3 ^ 13 * y ≡
      2 ^ (64 + e) * z [MOD 3 ^ 14] := by
  have h₁ : a + 3 ^ 14 * v ≡ a [MOD 3 ^ 14] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have h₂ := ((h₁.add_right _).trans h.symm).mul_left (2 ^ 63)
  rw [show 64 + e = 63 + (e + 1) by omega, pow_add, mul_assoc (2 ^ 63) (2 ^ (e + 1)) z]
  rw [show 2 ^ 64 * 3 ^ 13 * y = 2 ^ 63 * (2 * 3 ^ 13 * y) by ring, ← mul_add]
  exact h₂

end Dict

open Dict

/-- At the low end of the 64-position window, two words absorb any
of the required carries. The duration, output digit and sum offset
are chosen before the carry is known. -/
theorem correction13 (z : ℕ) (hz : ¬3 ∣ z) :
    ∃ e ζ H : ℕ, 91 ≤ e ∧ e ≤ 123 ∧ (ζ = 1 ∨ ζ = 2) ∧
      ∀ t : ℕ, t ≤ 31200 → ∃ u v : BWord,
        u.length = 64 + e ∧ v.length = 64 + e ∧ ones u = 13 ∧ ones v = 13 ∧
        numerator u + 2 ^ 64 * 3 ^ 13 * ζ ≡ 2 ^ (64 + e) * z [MOD 3 ^ 14] ∧
        numerator v + 2 ^ 64 * 3 ^ 13 * ζ ≡ 2 ^ (64 + e) * z [MOD 3 ^ 14] ∧
        numerator u + numerator v = H + 2 ^ 64 * 3 ^ 14 * t := by
  obtain ⟨e, y, i, j, k, a, ha, he, he', hy, hk, hj, hi, hw, hm⟩ := ready hz
  have h : Pair (label a) := all_pairs ha
  obtain ⟨s, hs⟩ := h
  let A := Dict.top i j k + 27 * label a
  have hm' : 2 ^ (e + 1) * z ≡ A + 2 * 3 ^ 13 * y [MOD 3 ^ 14] := hm
  refine ⟨e, y, 2 ^ 63 * (2 * A + 3 ^ 14 * s), by omega, he', hy, ?_⟩
  intro t ht
  obtain ⟨x, q, hx, hq, hsum⟩ := hs t ht
  obtain ⟨u, lu, ru, hu⟩ := hx.full (e := e) hk hj hi (by omega)
  obtain ⟨v, lv, rv, hv⟩ := hq.full (e := e) hk hj hi (by omega)
  refine ⟨u, v, lu, lv, ru, rv, ?_, ?_, ?_⟩
  · rw [hu]
    exact lift_congr hm' x
  · rw [hv]
    exact lift_congr hm' q
  · rw [hu, hv]
    change 2 ^ 63 * (A + 3 ^ 14 * x) + 2 ^ 63 * (A + 3 ^ 14 * q) = _
    calc
      _ = 2 ^ 63 * (2 * A + 3 ^ 14 * (x + q)) := by ring
      _ = _ := by rw [hsum]; ring

end CollatzLocal.Fold.Header
end
