module

public import Level.Count.Header.HeaderUpper
public import Level.Count.Comparison.CompactResult
public import Level.Count.Lift.LiftSlot

/-!
# Common reference for a group of upper rows

The reference depends on the initial residue and the capacity. It is fixed
for all later choices of the marks and for all available slot labels.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay
open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

def highBound (v : ℕ) := if v = 4 then 4601 else if v = 7 then 5236629 else 11196

def HighSlots (r d m x y e v : ℕ) (cost : ℕ → ℕ) : Prop :=
  ∃ A : ℕ, 2 ^ (m + d) ∣ A ∧ A + 3 ^ r * y ≡ 2 ^ (m + d + e) * x [MOD 3 ^ (r + 1)] ∧
    ∀ (j : ℕ) (w : BWord), w.length = d → ones w ≤ v → ∃ H : ℕ,
      Slot r x y (m + d + e) (cost j) H ∧
      H ≡ 2 ^ m * (3 ^ (r - ones w) * numerator w) [MOD 2 ^ (m + d)] ∧
      A ≤ H + 2 ^ (m + d) * 3 ^ (r + 1) ∧
      H ≤ A + 2 ^ (m + d) * 3 ^ (r + 1) * highBound v

theorem highSlots26 {cost : ℕ → ℕ} {m x y v : ℕ} (hx : ¬3 ∣ x)
    (hv : v = 7 ∨ v = 6) (hc : ∀ j, 481 ≤ cost j) :
    HighSlots 26 192 m x y 289 v cost := by
  obtain ⟨A, hd, he, hh⟩ := Header.upper26 Compact.full241 v m x y hv hx
  refine ⟨A, hd, he, ?_⟩
  intro j w hw hk
  obtain ⟨u, hl, ho, hm, hu, h₁, h₂⟩ := hh w hw hk
  have hb : highBound v = if v = 7 then 5236629 else 11196 := by
    rcases hv with rfl | rfl <;> decide
  rw [hb]
  refine ⟨2 ^ m * numerator u, ⟨hm, m, u, by omega, hl.trans_le (hc j), ho, rfl⟩, ?_, h₁, h₂⟩
  rw [pow_add]
  exact hu.mul_left' _

end CollatzLocal.Narrow.LiftReplay
end
