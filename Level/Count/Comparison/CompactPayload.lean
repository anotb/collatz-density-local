module

public import Level.Count.Word.Value

/-!
# Marked columns of a group of inverse words

All rows advance through one binary position at a time.  On a hit only
the chosen word gains a mark.  Its smaller external power of three
cancels the factor of three on the previous numerator.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Block
open CollatzPosDens.Level.FixedTime

def Payload {n : ℕ} (r d : ℕ) (f : Fin n → ℕ) (x : ℕ) : Prop :=
  ∃ w : Fin n → BWord, (∀ i, (w i).length = d ∧ ones (w i) = f i) ∧
    (∑ i, 3 ^ (r - f i) * Fold.numerator (w i)) = x

variable {r d n x : ℕ} {f : Fin n → ℕ}

theorem Payload.empty (r n : ℕ) : Payload (n := n) r 0 (fun _ => 0) 0 := by
  exact ⟨fun _ => [], fun _ => ⟨rfl, rfl⟩, by simp [Fold.numerator]⟩

theorem Payload.skip (h : Payload r d f x) : Payload r (d + 1) f x := by
  obtain ⟨w, hw, hx⟩ := h
  refine ⟨fun i => false :: w i, ?_, ?_⟩
  · intro i
    exact ⟨by simp [(hw i).1], by simpa [ones] using (hw i).2⟩
  · exact hx

theorem Payload.start (r n d : ℕ) : Payload (n := n) r d (fun _ => 0) 0 := by
  induction d with
  | zero => exact Payload.empty r n
  | succ d ih => exact ih.skip

theorem Payload.hit (h : Payload r d f x) (i : Fin n) (hi : f i < r) :
    Payload r (d + 1) (fun j => f j + if j = i then 1 else 0)
      (x + 2 ^ d * 3 ^ (r - 1 - f i)) := by
  obtain ⟨w, hw, hx⟩ := h
  let u : Fin n → BWord := fun j => if j = i then true :: w j else false :: w j
  refine ⟨u, ?_, ?_⟩
  · intro j
    have ho := (hw j).2
    have hl := (hw j).1
    by_cases hj : j = i
    · subst j
      simp [u, ones] at ho ⊢
      exact ⟨hl, ho⟩
    · simp [u, hj, ones] at ho ⊢
      exact ⟨hl, ho⟩
  · have he (j : Fin n) :
        3 ^ (r - (f j + if j = i then 1 else 0)) * Fold.numerator (u j) =
          3 ^ (r - f j) * Fold.numerator (w j) +
            if j = i then 2 ^ d * 3 ^ (r - 1 - f i) else 0 := by
      by_cases hj : j = i
      · subst j
        simp only [u, if_true, Fold.numerator, (hw i).1]
        rw [show r - (f i + 1) = r - 1 - f i by omega,
          show r - f i = r - 1 - f i + 1 by omega, pow_succ]
        ring
      · simp [u, hj, Fold.numerator]
    rw [Finset.sum_congr rfl (fun j _ => he j), Finset.sum_add_distrib, hx]
    simp

end CollatzLocal.Narrow.Block
end
