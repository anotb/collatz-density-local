module

public import Level.Count.Transform.Bridge
public import Level.Count.Transform.ParentSpan
public import Level.Count.Power.PowerPath

/-!
# From an arbitrary set of discounted skips to the short span

A trajectory of a small odd numerator handles the long-time cases.
The outer angle estimate and the discounted skips cover the rest.
No discounted check is needed beyond skip 219.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Bridge
open CollatzPosDens Five PowerLocal PowerGuard

/-- Signature of the outer angle estimate at conductor 39. -/
def OuterCase : Prop :=
  ∀ {s u : ℕ} {a : ℤ} {B : ℝ}, Trial s u a B → 39 ≤ s → 37 ≤ u →
    0.08684 ≤ (2 : ℝ) ^ u * a / 3 ^ s →
    ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ < C s * B

/-- Each displaced skip may choose its own anchor and its own discount. -/
def Schedule : Prop :=
  ∀ v : ℕ, 61 ≤ v → v ≤ 219 →
    ∃ u r δ : ℕ, v = u + r ∧ r ≤ 12 ∧ Grid u r δ ∧ FullAnchor u δ

theorem Schedule.span (h : Schedule) (hsmall : PowerPath.Family 128 270 300 190 44)
    (houter : OuterCase) : ShortSpan 61 228 := by
  intro s hs ht v hv hw hc a ha ho he hy B hB
  have e : Trial s v a B := ⟨hs, by omega, ha, ho, he, hy, hB⟩
  rcases le_or_gt ((2 : ℝ) ^ v * a / 3 ^ s) (3 / 32) with hθ | hθ
  · by_cases hq : 128 ≤ a ∨ 4 * (270 + v) < 9 * (s + 44)
    · have hn : v ≤ 219 := by
        rcases hq with hh | hh
        · have hd := first_le hh hθ hs
          unfold first at hd
          omega
        omega
      obtain ⟨u, r, δ, rfl, hr, hg, hd⟩ := h v hv hn
      exact interpolate_full hd hg hr hw e ht (by omega) hθ
    have hstrict := hsmall.strict hs (by omega : s ≤ 190) (by omega : v ≤ 300)
      (by omega) ha ho (by omega) he hy
    exact hstrict.trans_le (le_mul_of_one_le_right (C_pos s).le hB.1)
  exact houter e (by omega) (by omega) ((by norm_num : (0.08684 : ℝ) ≤ 3 / 32).trans hθ.le)

/-- The price at a later anchor checks a subset of the same rows. -/
private theorem checkRange_of_forall {f : ℕ → Bool} {l n : ℕ}
    (h : ∀ s, l ≤ s → s < l + n → f s = true) :
    Swap.checkRange f l n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Swap.checkRange, Bool.and_eq_true]
    exact ⟨ih (fun s hs ht => h s hs (by omega)), h _ (by omega) (by omega)⟩

theorem Grid.later {u v r δ : ℕ} (g : Grid u r δ) (h : u ≤ v) : Grid v r δ := by
  have hf : first (u + r) ≤ first (v + r) := by unfold first; omega
  refine ⟨g.1.trans hf, checkRange_of_forall ?_⟩
  exact fun s hs ht => Swap.checkRange_sound g.2 (hf.trans hs) (by omega)

def block (u δ len : ℕ) : Bool :=
  Swap.checkRange (fun r => decide (Grid u r δ)) 0 len

theorem grid_of_block {u v r δ len : ℕ} (h : block u δ len = true)
    (hu : u ≤ v) (hr : r < len) : Grid v r δ := by
  unfold block at h
  have he : decide (Grid u r δ) = true :=
    Swap.checkRange_sound (f := fun i => decide (Grid u i δ)) (lo := 0) (r := len)
      h (Nat.zero_le _) (by omega)
  exact (of_decide_eq_true he).later hu

end CollatzLocal.Narrow.Bridge
end
