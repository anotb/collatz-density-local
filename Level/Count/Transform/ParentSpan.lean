module

public import Level.Count.Power.PowerRange
import Level.Dyadic.Center

/-!
# The early unmarked estimate through conductor 145

The centered numerator has at most 228 leading binary divisions.
Bounds above this conductor are supplied by the subsequent plateau.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerLocal
open Finset CollatzPosDens Five Five.Marked

def ShortSpan (l r : ℕ) : Prop :=
  ∀ s : ℕ, 22 ≤ s → s ≤ 145 → ∀ u : ℕ, l ≤ u → u ≤ r →
    200 * (u + 1) < 317 * s → Win s u

variable {s l r m : ℕ} {B : ℝ}

theorem Span.short (h : Span l r) : ShortSpan l r := by
  intro d hd ht
  exact h d hd (by omega)

theorem ShortSpan.join (h₁ : ShortSpan l m) (h₂ : ShortSpan (m+1) r) :
    ShortSpan l r := by
  intro d hd ht v hv hw h
  rcases le_or_gt v m with h₃ | h₃
  · exact h₁ d hd ht v hv h₃ h
  exact h₂ d hd ht v h₃ hw h

theorem ShortSpan.peak (h : ShortSpan 0 228) (hs : 22 ≤ s) (ht : s ≤ 145)
    (p : Budget s B) (x : ResidueGroup s) (hx : IsUnit x) : ‖refLawDft s x‖ < C s * B := by
  obtain ⟨v,a,ha,hb,_,hu,he⟩ := Binary.center (by omega) x hx
  have hy := (Swap.s0_le_iff.mp (Swap.s0_centered (by omega : 15 ≤ s) ha hb)).2
  have hh := h s hs ht v (Nat.zero_le _) (by omega) hy
  subst x
  rcases lt_or_ge a 0 with hn | hp
  · rw [abs_of_neg hn] at hb
    have he := hh (-a) (by omega) ha.neg hb (by rw [Int.cast_neg];exact hu.neg) B p
    rwa [Int.cast_neg,mul_neg,Seed.conjugate,Complex.norm_conj] at he
  have hn : a ≠ 0 := by rintro rfl; simp at ha
  rw [abs_of_nonneg hp] at hb
  exact hh a (by omega) ha hb hu B p

theorem ShortSpan.early (h : ShortSpan 0 228) : ∀ d ≤ 145, ∀ x : ResidueGroup d, IsUnit x →
    ‖refLawDft d x‖ ≤ 1 / mixedWeight d := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases le_or_gt d 21 with ht | ht
    · exact Seed.extended d ht
    intro x hx
    let f (u : (ResidueGroup d)ˣ) := ‖refLawDft d (u : ResidueGroup d)‖
    obtain ⟨w, -, hw⟩ := exists_max_image univ f univ_nonempty
    have bound (y : ResidueGroup d) (hy : IsUnit y) : ‖refLawDft d y‖ ≤ f w := by
      obtain ⟨v, rfl⟩ := hy
      exact hw v (mem_univ _)
    apply (bound _ hx).trans
    change f w ≤ C d
    by_contra! bad
    have hc := C_pos d
    have hB : 1 ≤ f w / C d := (one_le_div hc).mpr bad.le
    have he : C d * (f w / C d) = f w := mul_div_cancel₀ _ hc.ne'
    have hp : Budget d (f w / C d) := by
      refine ⟨hB,?_⟩
      intro k hk y hy
      rcases hk.eq_or_lt with rfl | hl
      · rw [he]
        exact bound y hy
      exact (ih k hl (by omega) y hy).trans (le_mul_of_one_le_right (C_pos k).le hB)
    have hl := h.peak ht hd hp w w.isUnit
    rw [he] at hl
    exact lt_irrefl (f w) hl

end CollatzLocal.Narrow.PowerLocal
end
