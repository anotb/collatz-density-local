module

public import Level.Count.Selection.ProfileAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Soundness of the low-window plans
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.Cover

open LiftReplay

variable {c w i j n y h : ℕ} {a : Layout} {p : Profile} {u b v z : ℝ}

theorem each_sound {f : ℕ → Bool} (ht : each n f = true)
    (hi : 1 ≤ i) (hi' : i ≤ n) : f i = true := by
  have ht' := checkBelow_sound (i := i - 1) ht (by omega)
  rwa [Nat.sub_add_cancel hi] at ht'

theorem regular_sound (ht : regular (unpackProfile w) = true) : Regular (unpackProfile w) := by
  simp only [regular,decide_eq_true_eq] at ht
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := ht
  refine ⟨ha,hb,hc,hd,he,hf,hg,by simp [unpackProfile],?_,hh⟩
  intro k
  simp only [unpackProfile,bits]
  split
  · decide
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2 ^ 7))

theorem fits_sound (ht : fits p j a = true) : Gauss.Fits p j a := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,hh⟩ := ht
  exact ⟨⟨h₁,h₂⟩,h₃,h₄,h₅,h₆,fun _ hi hi' => of_decide_eq_true (each_sound hh hi hi')⟩

theorem plain_sound (ha : a.cap = 0) (ht : plain p a c = true)
    (hu : 0 ≤ u) (hc : u ≤ (c : ℝ) / 512) : Plain p a u := by
  refine ⟨ha,fun i hi hi' => ?_⟩
  have hh := each_sound ht hi hi'
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  have hle := tight_bound hh.2 hu hc
  rw [Nat.cast_sub hh.1] at hle
  exact le_sub_iff_add_le.mp hle

private theorem total_mono (f : ℕ → ℕ) : Monotone (prefixTotal f) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [prefixTotal]
  exact Nat.le_add_right _ _

theorem late_ordered (a : Layout) (h : ℕ) : a.ordered (late a h) := by
  refine ⟨fun _ _ _ => min_le_left _ _,?_⟩
  intro i j _ hij hj hi
  have hsum : prefixTotal a.keep i + a.keep j ≤ prefixTotal a.keep j := by
    cases j with
    | zero => omega
    | succ j =>
      rw [prefixTotal]
      exact Nat.add_le_add_right (total_mono a.keep (Nat.le_of_lt_succ hij)) _
  have hlast := total_mono a.keep hj
  unfold late at hi ⊢
  omega

def Covered (p : Profile) (a : Layout) (b z : ℝ) : Prop :=
  ∃ l : ℕ → ℕ, a.ordered l ∧ z ≤ (a.reserve p l : ℝ) ∧
    ∀ i, 1 ≤ i → i ≤ a.groups →
      500 * b * Real.sqrt (↑(a.x i + 23 * i) : ℝ) +
        (if i = a.groups then z else 0) + ↑(1414 * i : ℕ) ≤ (a.budget p l i : ℝ)

theorem interval_sound (ht : interval p a c y h = true)
    (hy : (y : ℝ) ≤ z) (he : z ≤ (endpoint a p h : ℝ))
    (hz : z = 500 * v * Real.sqrt (↑(a.suffix + 23) : ℝ))
    (hbv : b ^ 2 + v ^ 2 ≤ ((c : ℝ) / 512) ^ 2) : Covered p a b z := by
  simp only [interval,Bool.and_eq_true] at ht
  have hL : 0 < a.suffix + 23 := by omega
  have hp : z ≤ (a.reserve p (late a h) : ℝ) :=
    he.trans (Nat.cast_le.mpr (min_le_left _ _))
  have hq : z ≤ (net a p h a.groups : ℝ) :=
    he.trans (Nat.cast_le.mpr (min_le_right _ _))
  refine ⟨late a h,late_ordered a h,hp,fun i hi hi' => ?_⟩
  have hh := each_sound ht.2 hi hi'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  apply le_sub_iff_add_le.mp
  rw [← Nat.cast_sub hh.1]
  by_cases hie : i = a.groups
  · subst i
    rw [ite_eq_left rfl]
    exact diagonal_bound (W := width a a.groups) (r := net a p h a.groups) hL (by simpa using hh.2) hy hq hz hbv
  rw [ite_eq_right hie,add_zero]
  exact horizontal_bound (W := width a i) (r := net a p h i) hL
    (by simpa only [ite_eq_right hie] using hh.2) hy hz hbv

private theorem plan_sound (ht : plan p a c n w y = true)
    (hy : (y : ℝ) ≤ z) (he : tight c (a.suffix + 23) y ≠ true)
    (hz : z = 500 * v * Real.sqrt (↑(a.suffix + 23) : ℝ))
    (hv : 0 ≤ v) (hbv : b ^ 2 + v ^ 2 ≤ ((c : ℝ) / 512) ^ 2) : Covered p a b z := by
  induction n generalizing w y with
  | zero => exact (he ht).elim
  | succ n ih =>
    rw [plan,Bool.or_eq_true] at ht
    have hh := ht.resolve_left he
    rw [Bool.and_eq_true] at hh
    obtain ⟨hi,hs⟩ := hh
    rcases le_or_gt z (endpoint a p (w % 32) : ℝ) with hle|hlt
    · exact interval_sound hi hy hle hz hbv
    refine ih hs hlt.le ?_
    intro hend
    have hvc : v ≤ (c : ℝ) / 512 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hbv,sq_nonneg b]
    exact hlt.not_ge (hz.le.trans (tight_bound hend hv hvc))

theorem angled_sound (ha : a.cap ≠ 0) (ht : plan p a c n w 0 = true)
    (hu : 0 < u) (hc : u ≤ (c : ℝ) / 512) : Angled p a u := by
  have hpos : 0 < c := by
    by_contra! h
    simp only [show c = 0 by omega,Nat.cast_zero,zero_div] at hc
    exact hu.not_ge hc
  have hstart : tight c (a.suffix + 23) 0 ≠ true := by
    intro hi
    simp only [tight,decide_eq_true_eq,mul_zero,zero_pow (by decide : 2 ≠ 0)] at hi
    exact (not_le_of_gt (by positivity : 0 < (1000 * c) ^ 2 * (a.suffix + 23))) hi
  refine ⟨ha,?_⟩
  intro b v _ hv hb
  exact plan_sound (z := 500 * v * Real.sqrt (↑(a.suffix + 23) : ℝ)) ht
    (by rw [Nat.cast_zero]; positivity) hstart rfl hv
    (hb.trans (pow_le_pow_left₀ hu.le hc 2))

/-!
# The direction cover for the high and low windows

For a given vertical component choose the first rectangle reaching
its height. The horizontal component then fits by the checked corner
with the previous rectangle. This also handles a zero-width last offer.
-/

variable {t : ℕ}

theorem row_sound (ht : row p j w = true) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : u ≤ (cut w : ℝ) / 512) (hy : v ≤ (height w : ℝ) / 512) :
    Lower p j u ∧ 1000 * v * sigma (highWidth p) ≤ (upperRadius p j : ℝ) := by
  simp only [row,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  refine ⟨?_,short_bound ht.1 hv hy⟩
  rcases hu.eq_or_lt with hu|hu
  · exact Or.inl hu.symm
  have hn : cut w ≠ 0 := by
    intro he
    rw [he,Nat.cast_zero,zero_div] at hx
    exact hu.not_ge hx
  obtain ⟨hf,ha⟩ := ht.2.resolve_left hn
  refine Or.inr ⟨decode w,fits_sound hf,?_⟩
  split at ha
  · rename_i h
    exact Or.inl (plain_sound h ha hu.le hx)
  rename_i h
  exact Or.inr (angled_sound h ha hu hx)

private theorem corner {k x y : ℕ} (h : k ^ 2 ≤ x ^ 2 + y ^ 2)
    (hxy : u ^ 2 + v ^ 2 ≤ ((k : ℝ) / 512) ^ 2) (hv : (y : ℝ) / 512 ≤ v) :
    u ≤ (x : ℝ) / 512 := by
  have hk : (k : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hk,hxy,pow_le_pow_left₀ (by positivity) hv 2]

theorem cover_sound (hp : Regular p) (ht : cover p t = true) : Geometry p := by
  classical
  simp only [cover,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ht
  obtain ⟨hJ,hmax,hx,hy,hr,hd⟩ := ht
  refine ⟨hp,?_⟩
  intro u v hu hv huv
  let J := t % 16
  have hv' : v ≤ (p.shift : ℝ) / 512 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [huv,sq_nonneg u]
  have hex : ∃ j : ℕ, j ≤ J ∧ v ≤ (height (entry t j) : ℝ) / 512 :=
    ⟨J,le_rfl,hv'.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hy) (by norm_num))⟩
  let j := Nat.find hex
  have hj : j ≤ J := (Nat.find_spec hex).1
  have hj' : v ≤ (height (entry t j) : ℝ) / 512 := (Nat.find_spec hex).2
  have hx' : u ≤ (cut (entry t j) : ℝ) / 512 := by
    by_cases he : j = 0
    · rw [he]
      refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hx) (by norm_num))
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [huv,sq_nonneg v]
    have hy' : (height (entry t (j - 1)) : ℝ) / 512 < v := by
      apply lt_of_not_ge
      intro hy''
      exact Nat.find_min hex (show j - 1 < j by omega) ⟨by omega,hy''⟩
    have hcorner := of_decide_eq_true (each_sound hd (show 1 ≤ j by omega) hj)
    exact corner hcorner huv hy'.le
  have hrow : row p j (entry t j) = true :=
    checkBelow_sound hr (Nat.lt_succ_of_le hj)
  exact ⟨j,hj.trans hJ,(Nat.add_le_add_left hj (p.short - 2)).trans hmax,
    row_sound hrow hu hv hx' hj'⟩

theorem test_sound (ht : test w t = true) : Geometry (unpackProfile w) := by
  rw [test,Bool.and_eq_true] at ht
  exact cover_sound (regular_sound ht.1) ht.2

theorem scan_sound {words offset count : ℕ} {offers : ℕ → ℕ}
    (hs : scan words offers offset count = true) {i : ℕ} (hi : offset ≤ i) (hi' : i < offset + count) :
    Geometry (unpackProfile (bits words (72 * i) 72)) := by
  unfold scan at hs
  have ht := checkBelow_sound (i := i - offset) hs (by omega)
  simpa only [Nat.add_sub_of_le hi] using test_sound ht

end CollatzLocal.Narrow.Gauss.Cover
end
