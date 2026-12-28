module
public import D37SlideFrame
public import Level.Five.GateNarrowArcCombined
import Level.Dyadic.Center

/-! The duration in each cell of the primitive arc sweep is part of its
certificate. Keeping it allows use with count windows. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide
open Finset CollatzPosDens
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {s l u b : ℕ} {δ : ℝ} {x : ResidueGroup s} {a : ℤ}

def Width (K l : ℕ) : Prop := K ≤ 176 ∧ (3:ℕ)^K * 2^15 < 2^(K+l)

theorem enough {K d v : ℕ} (hw : Width K l) (hd : d ≤ K)
    (ha : 0 < a) (hb : 2^(v+1) * a ≤ (3:ℤ)^d) : v+17 ≤ d+l := by
  have h : (2:ℕ)^(v+1) ≤ 3^d := by
    exact_mod_cast ((le_mul_of_one_le_right (by positivity : (0:ℤ) ≤ 2^(v+1))
      (by omega : 1 ≤ a)).trans hb)
  have hh : (2:ℕ)^(v+1+(K-d)+15) < 2^(K+l) := by
    rw [pow_add,pow_add]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul h
      (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) (K-d)))) ?_
    rw [← pow_add, Nat.add_sub_of_le hd]
    exact hw.2
  have he : v+1+(K-d)+15 < K+l := lt_of_not_ge (fun he =>
    (not_le.mpr hh) (Nat.pow_le_pow_right (by decide) he))
  omega

def Timed (l : ℕ) (δ : ℝ) (x : ResidueGroup s) : Prop :=
  ∃ (n : ℕ) (A : ℕ → ℕ → ℂ), n ≤ s+l ∧ A 0 0 = 1 ∧
    arcCost x A n (arcPrice steepBound 1.0625 s) ≤ δ * steepBound s

theorem Timed.neg (h : Timed l δ x) : Timed l δ (-x) := by
  obtain ⟨n, A, hn, hA, he⟩ := h
  refine ⟨n, (fun i k => conj (A i k)), hn, by simp [hA], ?_⟩
  simpa only [arcCost, residual_neg, Complex.norm_conj] using he

theorem charge {c r : ℝ} (h : Tested s u b c r) (ht : u+17 ≤ s+l)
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

theorem allowed {K d v : ℕ} (h : ArcCover) (hw : Width K l)
    (hd : 1 ≤ d) (ht : d ≤ K) (hv : v ≤ 277) (hp : 0 < skipDiscount v)
    (a : ℤ) (ha : 0 < a) (ho : Odd a) (hb : 2^(v+1) * a ≤ (3:ℤ)^d)
    (hu : IsUnit (a : ResidueGroup d)) :
    Timed l (skipDiscount v) (2^v * (a : ResidueGroup d)) := by
  have hl := enough hw ht ha hb
  rcases lt_or_ge d 11 with hs | hs
  · obtain ⟨b, _, hdiv, hc⟩ := h.low d hd (by omega) v hv hp a ha ho hb hu
    exact charge hc hl hdiv (by simp)
  obtain ⟨b, hmax, hodd, hdiv⟩ := odd_lift d ho
  obtain ⟨i, hi, hdepth, hlo, hhi⟩ := angle_index ha hb
  obtain ⟨c, r, hleft, hright, hc⟩ := h.high v hv hp i hi b hmax hodd d hs (ht.trans hw.1) hdepth
  exact charge hc hl hdiv (abs_le.mpr ⟨by linarith only [hlo,hleft],
    by linarith only [hhi,hright]⟩)

def Grid (l : ℕ) (x : ResidueGroup s) : Prop :=
  ∃ (r : ℕ) (δ : ℝ), r < s ∧ gridPrice steepBound s r δ < steepBound s ∧
    ∀ j ≤ r, (3 : ℕ)^j ≤ 2^r → Timed l δ (gridFreq x r j)

theorem certified {K : ℕ} (h : ArcCover) (hw : Width K l) (hs : 0 < s) (ht : s ≤ K)
    (hx : IsUnit x) : Grid l x := by
  obtain ⟨u, a, ha, hb, _, hu, rfl⟩ := Binary.center hs x hx
  have hp : 0 < |a| := abs_pos.mpr (by rintro rfl; simp at ha)
  have hc : (2 : ℤ) ^ (u+1) ≤ 3^s :=
    (le_mul_of_one_le_right (by positivity) (by omega : 1 ≤ |a|)).trans hb
  have hl : u ≤ 277 := by
    by_contra! hbad
    have hge : (2 : ℤ)^279 ≤ 3^176 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 279 ≤ u+1)).trans
        (hc.trans (pow_le_pow_right₀ (by norm_num) (ht.trans hw.1)))
    rw [show 279 = 9 * 31 by decide, pow_mul] at hge
    norm_num at hge
  obtain ⟨v, hv, hvp, hr, hprice⟩ := skip_prices u hl s hs (ht.trans hw.1) hc
  refine ⟨u-v, skipDiscount v, hr, hprice, ?_⟩
  intro j hj hgood
  have hj' := hj.trans_lt hr
  have hc' : 2 ^ (v+1) * |a| ≤ (3 : ℤ) ^ (s-j) :=
    grid_center hj'.le (by rwa [Nat.add_sub_of_le hv]) hgood
  have he : (2 : ResidueGroup s)^u = 2^(v+(u-v)) :=
    by rw [Nat.add_sub_of_le hv]
  rw [he, grid_freq]
  have hy : IsUnit (a : ResidueGroup (s-j)) := by
    simpa only [map_intCast] using (hu.map (residueReduction (Nat.sub_le s j)))
  have hh := allowed h hw (d:=s-j) (by omega) (by omega) (hv.trans hl) hvp
  rcases lt_or_ge a 0 with hneg | hnonneg
  · rw [abs_of_neg hneg] at hc'
    have h' := (hh (-a) (by omega) ha.neg hc' (by rw [Int.cast_neg]; exact hy.neg)).neg
    simpa only [Int.cast_neg, mul_neg, neg_neg] using h'
  rw [abs_of_nonneg hnonneg] at hp hc'
  exact hh a hp ha hc' hy

#print axioms enough
#print axioms certified
end
end CollatzLocal.Narrow.Slide
end
