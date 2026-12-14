module

public import Level.Count.Power.PowerLocalCover
public import Level.Count.Power.PowerSeedExtended
public import Level.Count.Power.PowerBound
import Level.Dyadic.Center

/-!
# Separating the remaining elementary skips

The induction permits one common multiplicative allowance through
the current depth. A strict inequality at the peak then removes it.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerLocal
open Finset CollatzPosDens Five Five.Marked

def Budget (s : ℕ) (B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ d ≤ s, ∀ y : ResidueGroup d, IsUnit y → ‖refLawDft d y‖ ≤ C d * B

def Win (s u : ℕ) : Prop :=
  ∀ a : ℤ, 0 < a → Odd a → 2 ^ (u + 1) * a ≤ (3 : ℤ) ^ s →
    IsUnit (a : ResidueGroup s) → ∀ B, Budget s B →
      ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ < C s * B

def Span (l r : ℕ) : Prop :=
  ∀ s : ℕ, 22 ≤ s → s ≤ 190 → ∀ u : ℕ, l ≤ u → u ≤ r →
    200 * (u + 1) < 317 * s → Win s u

variable {s u l r m : ℕ} {B : ℝ}

theorem Budget.pos (p : Budget s B) : 0 < B := zero_lt_one.trans_le p.1

theorem Budget.restrict (p : Budget s B) {t : ℕ} (ht : t ≤ s) : Budget t B :=
  ⟨p.1,fun d hd => p.2 d (hd.trans ht)⟩

theorem Budget.discount (p : Budget s B) {δ : ℝ} {x : ResidueGroup s}
    (hx : IsUnit x) (h : DiscountTest C 1 δ x) :
    ‖refLawDft s x‖ ≤ δ * C s * B := by
  obtain ⟨n,A,h₀,ht⟩ := h
  have he (d : ℕ) (y : ResidueGroup d) : clock 1 d y = refLawDft d y := by
    simp only [clock,one_pow,dft_one]
  rw [← he]
  refine (clock_estimate (norm_one : ‖(1 : ℂ)‖ = 1) hx C (B := 1)
    (by norm_num [after]) A h₀ n p.1 ?_).trans (mul_le_mul_of_nonneg_right ht p.pos.le)
  intro d hd y hy
  rw [he]
  exact p.2 _ hd _ hy

theorem Budget.strict (p : Budget s B) {δ : ℝ} {x : ResidueGroup s}
    (hd : δ < 1) (hx : IsUnit x) (h : DiscountTest C 1 δ x) :
    ‖refLawDft s x‖ < C s * B := by
  exact (p.discount hx h).trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_of_lt_one_left (C_pos _) hd) p.pos)

theorem Span.join (h₁ : Span l m) (h₂ : Span (m + 1) r) : Span l r := by
  intro d hd ht v hv hw h
  rcases le_or_gt v m with h₃ | h₃
  · exact h₁ d hd ht v hv h₃ h
  exact h₂ d hd ht v h₃ hw h

theorem Span.peak (h : Span 0 300) (hs : 22 ≤ s) (ht : s ≤ 190)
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

theorem Span.early (h : Span 0 300) : PowerTile.Early := by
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

theorem Span.mixed (h : Span 0 300) : MixedProfile := h.early.mixed

end CollatzLocal.Narrow.PowerLocal
end
