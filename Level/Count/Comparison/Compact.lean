module

public import Level.Count.Comparison.CompactProof

/-!
# Short representatives at fourteen trits

The three budget tests spend up to one, three and four high marks
respectively, then leave all the remaining marks unrestricted.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact
open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

set_option maxRecDepth 4096 in
theorem bounded7 : Bounded 7 71000000000000 :=
  bounded_of_complete (d := 47) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bounded8 : Bounded 8 551000000000 :=
  bounded_of_complete (d := 40) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bounded9Short :
    ∀ x : ℕ, ¬3 ∣ x → ∃ w : BWord, w.length = 35 ∧ ones w = 9 ∧
      numerator w ≡ x [MOD 3 ^ 14] ∧ numerator w ≤ 22000000000 :=
  exact_of_complete (d := 35) (r := 9) (b := 22000000000) (k := 4)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem bounded9 : Bounded 9 22000000000 := by
  intro x hx
  obtain ⟨w, hw, h⟩ := bounded9Short x hx
  exact ⟨w, by omega, h⟩

end CollatzLocal.Narrow.Compact
end
