module

public import Level.Count.Word.Value

/-!
# Reachable ternary classes at fixed cost

A binary word records shortcut steps taken backwards. Its terminal class is
tested modulo `3^q`. A word may end in doublings, so the receiver may be even.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime

/-- A route uses exactly `C` binary steps and `R` odd inversions.
The congruence includes the factor of `3^R` consumed in those inversions. -/
def Routed (G : Finset ℕ) (q R C x : ℕ) : Prop :=
  ∃ w : BWord, w.length = C ∧ ones w = R ∧
    ∃ y ∈ G, y < 3 ^ q ∧ Fold.numerator w + 3 ^ R * y ≡ 2 ^ C * x [MOD 3 ^ (q + R)]

/-- Number of unsuccessful classes in digit `i`. -/
noncomputable def bad (G : Finset ℕ) (q R C i : ℕ) : ℕ := by
  classical
  exact #{X ∈ range (3 ^ (q + R - 1)) | ¬ Routed G q R C (i + 3 * X)}

/-- At most `1/d` of the `s`-trit extensions of each selected class fail. -/
def LiftLoss (G F : Finset ℕ) (q s d : ℕ) : Prop :=
  ∀ y ∈ G, d * #{v ∈ range (3 ^ s) | y + 3 ^ q * v ∉ F} ≤ 3 ^ s

/-- The deficit is measured in units of `1/65536` bit. -/
def Deficit (G : Finset ℕ) (q R C x : ℕ) : Prop :=
  ∀ i, (i = 1 ∨ i = 2) →
    (bad G q R C i) ^ 65536 * 2 ^ x ≤ (3 ^ (q + R - 1)) ^ 65536

variable {G F : Finset ℕ} {q R C i x y z : ℕ}

theorem Routed.congr (h : Routed G q R C x) (he : x ≡ z [MOD 3 ^ (q + R)]) :
    Routed G q R C z := by
  obtain ⟨w, hw, hr, a, ha, hb, hc⟩ := h
  exact ⟨w, hw, hr, a, ha, hb, hc.trans (he.mul_left _)⟩

theorem bad_le (G : Finset ℕ) (q R C i : ℕ) :
    bad G q R C i ≤ 3 ^ (q + R - 1) := by
  classical
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem Deficit.zero (G : Finset ℕ) (q R C : ℕ) : Deficit G q R C 0 := by
  intro i _
  rw [pow_zero, mul_one]
  exact Nat.pow_le_pow_left (bad_le ..) _

theorem Deficit.weaken (h : Deficit G q R C x) (hy : y ≤ x) : Deficit G q R C y := by
  intro i hi
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hy)).trans (h i hi)

end CollatzLocal.Narrow
end
