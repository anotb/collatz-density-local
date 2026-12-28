module
public import D37SlideNears
import Level.Dyadic.Center

/-! An absolute time allowance for the skip plus the complete row. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide.Cut
open Finset CollatzPosDens
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

variable {s l u b : ℕ} {δ : ℝ} {x : ResidueGroup s} {a : ℤ}

def Timed (l : ℕ) (δ : ℝ) (x : ResidueGroup s) : Prop :=
  ∃ (n : ℕ) (A : ℕ → ℕ → ℂ), n ≤ l ∧ A 0 0 = 1 ∧
    arcCost x A n (arcPrice steepBound 1.0625 s) ≤ δ * steepBound s

theorem Timed.neg (h : Timed l δ x) : Timed l δ (-x) := by
  obtain ⟨n, A, hn, hA, he⟩ := h
  refine ⟨n, (fun i k => conj (A i k)), hn, by simp [hA], ?_⟩
  simpa only [arcCost, residual_neg, Complex.norm_conj] using he

theorem charge {c r : ℝ} (h : Tested s u b c r) (ht : u+17 ≤ l)
    (hb : (2 : ℤ) ^ 17 ∣ a + b * 3 ^ s)
    (ha : |(2 : ℝ) ^ u * a / 3 ^ s - c| ≤ r) :
    Timed l (skipDiscount u) (2 ^ u * (a : ResidueGroup s)) := by
  obtain ⟨T⟩ := h
  have hp (j : ℕ) (_ : j ≤ T.n) : 0 ≤ arcPrice steepBound 1.0625 s j := by
    rw [arcPrice]
    split
    · exact (steep_pos _).le
    · positivity
  have h' : Timed l (skipDiscount u) (-(2 ^ u * (a : ResidueGroup s))) :=
    ⟨T.n, T.row, T.time.trans ht, T.start, T.sound hp hb ha⟩
  simpa only [neg_neg] using h'.neg

theorem allowed {d v : ℕ} (h : ArcCover) (hl : v+17 ≤ l)
    (hd : 1 ≤ d) (ht : d ≤ 176) (hv : v ≤ 277) (hp : 0 < skipDiscount v)
    (a : ℤ) (ha : 0 < a) (ho : Odd a) (hb : 2^(v+1) * a ≤ (3:ℤ)^d)
    (hu : IsUnit (a : ResidueGroup d)) :
    Timed l (skipDiscount v) (2^v * (a : ResidueGroup d)) := by
  rcases lt_or_ge d 11 with hs | hs
  · obtain ⟨b, _, hdiv, hc⟩ := h.low d hd (by omega) v hv hp a ha ho hb hu
    exact charge hc hl hdiv (by simp)
  obtain ⟨b, hmax, hodd, hdiv⟩ := odd_lift d ho
  obtain ⟨i, hi, hdepth, hlo, hhi⟩ := angle_index ha hb
  obtain ⟨c, r, hleft, hright, hc⟩ := h.high v hv hp i hi b hmax hodd d hs ht hdepth
  exact charge hc hl hdiv (abs_le.mpr ⟨by linarith only [hlo,hleft],
    by linarith only [hhi,hright]⟩)

def Grid (x : ResidueGroup s) : Prop :=
  ∃ (r : ℕ) (δ : ℝ), r < s ∧ r ≤ span s ∧ gridPrice steepBound s r δ < steepBound s ∧
    ∀ j ≤ r, (3 : ℕ)^j ≤ 2^r → Timed (span s-r) δ (gridFreq x r j)

theorem certified (h : ArcCover) (hs : 0 < s) (ht : s ≤ 176)
    (hx : IsUnit x) : Grid x := by
  obtain ⟨u, a, ha, hb, _, hu, rfl⟩ := Binary.center hs x hx
  have hp : 0 < |a| := abs_pos.mpr (by rintro rfl; simp at ha)
  have hc : (2 : ℤ) ^ (u+1) ≤ 3^s :=
    (le_mul_of_one_le_right (by positivity) (by omega : 1 ≤ |a|)).trans hb
  have hl : u ≤ 277 := by
    by_contra! hbad
    have hge : (2 : ℤ)^279 ≤ 3^176 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 279 ≤ u+1)).trans
        (hc.trans (pow_le_pow_right₀ (by norm_num) ht))
    rw [show 279 = 9 * 31 by decide, pow_mul] at hge
    norm_num at hge
  obtain ⟨v, hv, hvp, hr, hprice⟩ := skip_prices u hl s hs ht hc
  have hm := span_ok ht hc
  refine ⟨u-v, skipDiscount v, hr, by omega, hprice, ?_⟩
  intro j hj hgood
  have hj' := hj.trans_lt hr
  have hc' : 2 ^ (v+1) * |a| ≤ (3 : ℤ) ^ (s-j) :=
    grid_center hj'.le (by rwa [Nat.add_sub_of_le hv]) hgood
  have he : (2 : ResidueGroup s)^u = 2^(v+(u-v)) :=
    by rw [Nat.add_sub_of_le hv]
  rw [he, grid_freq]
  have hy : IsUnit (a : ResidueGroup (s-j)) := by
    simpa only [map_intCast] using (hu.map (residueReduction (Nat.sub_le s j)))
  have hh := allowed h (by omega : v+17 ≤ span s-(u-v)) (d:=s-j) (by omega) (by omega) (hv.trans hl) hvp
  rcases lt_or_ge a 0 with hneg | hnonneg
  · rw [abs_of_neg hneg] at hc'
    have h' := (hh (-a) (by omega) ha.neg hc' (by rw [Int.cast_neg]; exact hy.neg)).neg
    simpa only [Int.cast_neg, mul_neg, neg_neg] using h'
  rw [abs_of_nonneg hnonneg] at hp hc'
  exact hh a hp ha hc' hy

#print axioms certified
end
end CollatzLocal.Narrow.Slide.Cut
end
