module

public import Level.Count.Header.HeaderBase

/-!
# Checking intervals and digit tables for inverse masks

Each row stores a decreasing list of exponents and the number of consecutive
powers of two that it covers. A positive stride switches the verifier to
an arithmetic progression, where every row must supply one witness.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header
open CollatzPosDens.Level.FixedTime

def valid : ℕ → List ℕ → Bool
  | _, [] => true
  | D, a :: b => decide (a < D) && valid a b

def value : List ℕ → ℕ
  | [] => 0
  | a :: b => 2 ^ a + 3 * value b

theorem realize_list {D : ℕ} (s : List ℕ) (h : valid D s = true) (p : ℕ) :
    Realizes D s.length p (value s) := by
  induction s generalizing D with
  | nil =>
    have hm : Realizes 0 0 p 0 := ⟨[], rfl, rfl, Nat.ModEq.rfl⟩
    exact hm.pad (Nat.zero_le D)
  | cons a b ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hl, hw, hm⟩ := ih h.2
    refine Realizes.pad (D := a + 1) ?_ h.1
    refine ⟨true :: w, by simp [hl], ?_, ?_⟩
    · simpa [ones] using hw
    · rw [numerator, hl, value]
      exact (hm.mul_left _).add_left _

variable {D r p q n m x y : ℕ}

def term (q x i : ℕ) : ℕ := if q = 0 then x * 2 ^ i else x + q * i

def Segment (D r p q x n : ℕ) : Prop :=
  ∀ i < n, Realizes D r p (term q x i)

theorem Segment.join (a : Segment D r p q x n) (b : Segment D r p q y m)
    (he : y ≡ term q x n [MOD 3 ^ p]) :
    Segment D r p q x (n + m) := by
  intro i hi
  by_cases h : i < n
  · exact a _ h
  refine (b (i-n) (by omega)).congr ?_
  have hh : i = n + (i - n) := by omega
  by_cases hz : q = 0
  · simp only [term, hz, ↓reduceIte] at he ⊢
    refine (he.mul_right _).trans ?_
    rw [mul_assoc, ← pow_add, ← hh]
  · simp only [term, ite_eq_right hz] at he ⊢
    refine (he.add_right _).trans ?_
    rw [add_assoc, ← mul_add, ← hh]

def check (D r p q : ℕ) : ℕ → ℕ → List (ℕ × List ℕ) → Bool
  | _, n, [] => decide (n = 0)
  | x, n, (c, s) :: rows =>
      decide (c ≤ D + 1) && decide (q = 0 ∨ c = 1) &&
      valid (D + 1 - c) s && decide (s.length = r) &&
      decide (value s % 3 ^ p = x % 3 ^ p) &&
      check D r p q (term q x c % 3 ^ p) (n - c) rows

theorem verify (rows : List (ℕ × List ℕ)) (hc : check D r p q x n rows = true) :
    Segment D r p q x n := by
  induction rows generalizing x n with
  | nil =>
    simp only [check, decide_eq_true_eq] at hc
    exact fun _ hi => (Nat.not_lt_zero _ (hc ▸ hi)).elim
  | cons row rows ih =>
    obtain ⟨c, s⟩ := row
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hd, hq⟩, hs⟩, hr⟩, hv⟩, ht⟩ := hc
    have hhead : Segment D r p q x c := by
      intro i hi
      have hh := (realize_list s hs p).congr (show value s ≡ x [MOD 3 ^ p] from hv)
      rw [hr] at hh
      by_cases hz : q = 0
      · rw [term, ite_eq_left hz]
        exact (hh.shift i).pad (by omega)
      · have : i = 0 := by omega
        rw [term, ite_eq_right hz, this, mul_zero, add_zero]
        exact hh.pad (by omega)
    exact fun i hi => (hhead.join (ih ht) (Nat.mod_modEq _ _)) i (by omega)

theorem Segment.full (a : Segment D r (p + 1) 0 1 (2 * 3 ^ p)) :
    Full D r (p + 1) := by
  intro x hx
  obtain ⟨e, he, hm⟩ := cycle p 0 hx
  exact (a e he).congr (by simpa [term] using hm)

theorem Segment.writes {g k h z : ℕ}
    (a : Segment D g (k + h) (3 ^ k) z (3 ^ h)) : Writes D g k h z := by
  intro i hi
  simpa only [term, ite_eq_right (by positivity : (3 : ℕ) ^ k ≠ 0)] using a i hi

end CollatzLocal.Fold.Header
end
