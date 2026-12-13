module

public import Level.Descent.Density.Bridge

/-! Check short drops for the first 8192 integers by induction. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

def drops (x : ℕ) : ℕ → ℕ → Bool
  | 0, y => decide (0 < y ∧ y < x)
  | i + 1, y => decide (0 < y ∧ y < x) || drops x i (tmap y)

theorem short_drops : ∀ a < 90, ∀ b < 91,
    let i := a * 91 + b
    drops (i + 2) 81 (i + 2) = true := by
  decide +kernel

theorem drop_ok {x : ℕ} (hx : ∀ y, 0 < y → y < x → Settles y)
    (i y : ℕ) (h : drops x i y = true) : Settles y := by
  induction i generalizing y with
  | zero =>
    rw [drops,decide_eq_true_eq] at h
    exact hx y h.1 h.2
  | succ i ih =>
    rw [drops,Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.elim (fun hh => hx y hh.1 hh.2) (fun hh =>
      visit_short (G := fun n => n = 1) (ih _ hh))

theorem eight_k {x : ℕ} (hx : 0 < x) (hb : x < 8192) : Settles x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.eq_or_lt_of_le hx with hx|hx
    · exact ⟨0,hx.symm⟩
    have h : drops x 81 x = true := by
      have hh := short_drops ((x - 2) / 91) (by omega) ((x - 2) % 91) (by omega)
      change drops ((x - 2) / 91 * 91 + (x - 2) % 91 + 2) 81 _ = true at hh
      rwa [show (x - 2) / 91 * 91 + (x - 2) % 91 + 2 = x by omega] at hh
    exact drop_ok (fun y hy hlt => ih y hlt hy (hlt.trans hb)) _ _ h

end CollatzLocal.Descent.Record
end
