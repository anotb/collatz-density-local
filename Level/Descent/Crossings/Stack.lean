module

public import Level.Descent.Crossings.Rise

/-! Over the top stack the eventual landing test commutes with the dynamics. -/

@[expose] public section
namespace CollatzLocal.Line
open CollatzLocal.Descent hiding weight
open Finset CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime
variable {a h i k P n Y : ℕ} {E : Finset ℕ}

theorem mask_stack (ha : 0 < a) (hy : Y ≤ a) (hp : 2 ^ (2 * h) * (3 * a) ≤ P)
    (hd : 3 ^ n ∣ a) (hk : 2 ^ 40 ≤ k) (hm : k ^ 2 ≤ n) (hi : i ≤ h) :
    observe 1 k n (6 * P) (mask Y E (crossed (2 ^ h * a) i)) ≤ i *
      (observe 1 k n (6 * P) (mask Y E (cross (2 ^ h * a))) +
      (2 * h : ℕ) * (1700000 / (n : ℝ) ^ 2)) := by
  induction i with
  | zero => simp [observe, mask, crossed, advance]
  | succ i ih =>
    have hh := Nat.le_of_succ_le hi
    let g := crossed (2 ^ h * a) i
    have h1 (x : ℕ) : |mask Y E g x| ≤ 1 := by
      unfold mask
      split
      · exact step_diff ..
      · norm_num
    have h2 (x : ℕ) (hx : mask Y E g x ≠ 0) :
        3 * a ≤ x ∧ x < 2 ^ (2 * h) * (3 * a) :=
      crossed_span hh x (fun h => hx (by rw [mask]; split <;> first | exact h | rfl))
    have hs := shift_stack ha (B := 1) ha hp hd hk hm h1 h2
    have eq (x : ℕ) : mask Y E g (tmap x) = mask Y E (g ∘ tmap) x := by
      by_cases hg : g (tmap x) = 0
      · simp [mask, hg]
      have ht := (crossed_span hh (tmap x) hg).1
      have := (twice_bounds x).2
      rw [mask, mask, Function.comp_apply, propext (miss_shift (x := x) (Y := Y) (E := E)
        (by omega) (by omega))]
    have he (x : ℕ) : mask Y E (crossed (2 ^ h * a) (i + 1)) x =
        mask Y E (cross (2 ^ h * a)) x + (mask Y E g ∘ tmap) x := by
      rw [Function.comp_apply, eq]
      simp only [mask, g, crossed, cross, Function.comp_apply, advance, Function.iterate_succ_apply]
      split <;> ring
    rw [observe_split he, Nat.cast_succ]
    unfold g at hs
    linarith only [hs, ih hh]

end CollatzLocal.Line
end
