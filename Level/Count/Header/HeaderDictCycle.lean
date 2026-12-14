module

public import Level.Count.Header.HeaderDictBits
public import Level.Count.Header.HeaderDictTape

/-!
# A cycle of admissible correction rows

Each accepted entry fixes the top three positions of both words and the
same ten-mark list. Moving the input forward one position in the cycle
lowers the necessary duration by one while preserving the right side.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header.Dict

def Ready (x : ℕ) : Prop := ∃ e y i j k a, Valid x 1 e y i j k a

def Span (x n : ℕ) : Prop := ∀ t < n, Ready (x * 2 ^ t)

variable {x w e y i j k a n m z : ℕ}

theorem Valid.span (h : Valid x w e y i j k a) : Span x w := by
  obtain ⟨ha, he, he', hy, hk, hj, hi, hw, hv⟩ := h
  intro t ht
  refine ⟨e - t, y, i, j, k, a, ha, by omega, by omega, hy, hk, hj, hi, by omega, ?_⟩
  rw [← mul_assoc, mul_right_comm, ← pow_add, show e - t + 1 + t = e + 1 by omega]
  exact hv

theorem Ready.congr (h : Ready x) (he : x ≡ y [MOD 3 ^ 14]) : Ready y := by
  obtain ⟨e, u, i, j, k, a, ha, he₁, he₂, hu, hk, hj, hi, hw, hv⟩ := h
  have hm : 2 ^ (e + 1) * x ≡ top i j k + 27 * label a + 2 * 3 ^ 13 * u [MOD 3 ^ 14] := hv
  exact ⟨e, u, i, j, k, a, ha, he₁, he₂, hu, hk, hj, hi, hw, (he.symm.mul_left _).trans hm⟩

theorem Span.join (h : Span x n) (g : Span y m) (he : y ≡ x * 2 ^ n [MOD 3 ^ 14]) :
    Span x (n + m) := by
  intro t ht
  by_cases hl : t < n
  · exact h _ hl
  refine (g (t - n) (by omega)).congr ?_
  rw [show t = n + (t - n) by omega]
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc]
  exact he.mul_right _

theorem Span.finish (h : Span 1 (2 * 3 ^ 13)) (hz : ¬3 ∣ z) : Ready z := by
  obtain ⟨j, hj, hv⟩ := cycle 13 0 hz
  exact (h j hj).congr hv

theorem verified {t u : ℕ} (h : verify t x n u = true) : Span x n := by
  induction t generalizing x n u with
  | zero =>
    simp only [verify, decide_eq_true_eq] at h
    exact fun _ hi => (Nat.not_lt_zero _ (h ▸ hi)).elim
  | succ t ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    exact fun i hi => (h.1.span.join (ih h.2) (Nat.mod_modEq _ _)) i (by omega)

theorem Verified.span (h : Verified x n) : Span x n := by
  induction h with
  | leaf t v hv => exact verified hv
  | join a b he ih ih' =>
    subst_vars
    exact ih.join ih' (Nat.mod_modEq _ _)

theorem ready (hz : ¬3 ∣ z) : Ready z := tape.span.finish hz

end CollatzLocal.Fold.Header.Dict
end
