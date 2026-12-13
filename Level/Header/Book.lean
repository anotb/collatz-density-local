module

public import Level.Header.Table
import all Level.Five.BlockLead

/-!
# Filling the leading positions

The shorter list of three positions fits after seven freely chosen
positions. Near the upper end we use six leading positions instead.
-/

@[expose] public section
namespace FourRoute.Wide

def Header (r W : ℕ) : Prop :=
  ∀ {B : ℕ}, 1 ≤ B → ∀ x : ℤ, ¬ (3 : ℤ) ∣ x →
    ∃ v, Row r W v ∧ v * 2 ^ B ≡ x [ZMOD Q]

structure Book : Prop where
  low : Header 3 203
  high : Header 6 36

theorem Span.header {r W : ℕ} (h : Span r W 0 118098) : Header r W := by
  intro B hB x hx
  obtain ⟨e, hlo, hhi, hx'⟩ := leading_pow 10 (B-1) x hx
  change e ≤ B - 1 + 118098 at hhi
  obtain ⟨v, hv, he⟩ := h (e-B) (Nat.zero_le _) (by omega)
  refine ⟨v, hv, ?_⟩
  have hm := he.mul_right ((2 : ℤ) ^ B)
  rw [← pow_add, Nat.sub_add_cancel (by omega : B ≤ e)] at hm
  exact hm.trans (show (2 : ℤ) ^ e ≡ x [ZMOD Q] from hx')

end FourRoute.Wide
end
