module

public import Level.Count.Selection.ProfileInterval
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Tactic.Choose
public import Level.Count.Selection.ProfileProduct
public import Mathlib.Data.Finset.Max

/-!
# The clipped normal comparison at a digit split

The best input received at each output digit gives a finite normal
mixture. Empty inputs are omitted, and a full input forces every output
digit to be full. Neither endpoint requires an infinite quantile.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

/-! ## Comparing the logarithmic slopes at a tangent point -/

noncomputable section
open Set Filter Finset
open scoped Topology

variable {P f L : ℝ → ℝ} {s : ℝ}

theorem ratio_peak {f g l r : ℝ → ℝ} {x : ℝ} (hf : ∀ y, 0 < f y) (hg : ∀ y, 0 < g y)
    (hdf : ∀ y, HasDerivAt f (l y * f y) y)
    (hdg : ∀ y, HasDerivAt g (r y * g y) y)
    (he : l x = r x) (hm : Antitone (fun y => l y - r y)) (y : ℝ) :
    f y / g y ≤ f x / g x := by
  let D (z : ℝ) := (l z - r z) * f z / g z
  have hd (z : ℝ) : HasDerivAt (fun t => f t / g t) (D z) z := by
    have hz := hg z
    convert! (hdf z).fun_div (hdg z) hz.ne' using 1
    unfold D
    field_simp
  have hc : Continuous (fun t => f t / g t) :=
    continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  rcases lt_trichotomy y x with h | h | h
  · obtain ⟨z,hz,hD⟩ := exists_hasDerivAt_eq_slope _ D h hc.continuousOn (fun z _ => hd z)
    have h₁ : 0 ≤ l z - r z := by
      have h₂ := hm hz.2.le
      change l x - r x ≤ l z - r z at h₂
      rwa [he, sub_self] at h₂
    have h₃ : 0 ≤ D z := div_nonneg (mul_nonneg h₁ (hf z).le) (hg z).le
    rw [hD, le_div_iff₀ (sub_pos.mpr h), zero_mul, sub_nonneg] at h₃
    exact h₃
  · rw [h]
  obtain ⟨z,hz,hD⟩ := exists_hasDerivAt_eq_slope _ D h hc.continuousOn (fun z _ => hd z)
  have h₁ : l z - r z ≤ 0 := by
    have h₂ := hm hz.1.le
    change l z - r z ≤ l x - r x at h₂
    rwa [he, sub_self] at h₂
  have h₃ : D z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h₁ (hf z).le) (hg z).le
  rw [hD, div_le_iff₀ (sub_pos.mpr h), zero_mul, sub_nonpos] at h₃
  exact h₃

/-- The hypotheses on a positive probability density and its logarithmic derivative. -/
structure Curvature (P f L : ℝ → ℝ) (s : ℝ) : Prop where
  pos : 0 < s
  prob : ∀ x, P x ∈ Set.Ioo (0 : ℝ) 1
  left : Tendsto P atBot (𝓝 0)
  right : Tendsto P atTop (𝓝 1)
  dens : ∀ x, HasDerivAt P (f x) x
  positive : ∀ x, 0 < f x
  score : ∀ x, HasDerivAt f (L x * f x) x
  anti : Antitone fun x => L x + s ^ 2 * x

private theorem affine_deriv (s b y : ℝ) : HasDerivAt (fun t => s * t + b) s y := by
  simpa using ((hasDerivAt_id' y).const_mul s).add_const b

theorem Curvature.envelope (h : Curvature P f L s) (x : ℝ) :
    ∃ b A : ℝ, 0 < A ∧ f x = A * (pdf (s * x + b) * s) ∧
      ∀ y, f y ≤ A * (pdf (s * y + b) * s) := by
  let b := -(L x + s ^ 2 * x) / s
  let g (y : ℝ) := pdf (s * y + b)
  let r (y : ℝ) := -(s * y + b) * s
  have hs := h.pos
  have he : L x = r x := by
    unfold r b
    field_simp
    ring
  have hd (y : ℝ) : HasDerivAt g (r y * g y) y := by
    have hg := (pdf_deriv _).comp y (affine_deriv s b y)
    unfold r g
    rw [mul_right_comm _ s]
    exact hg
  have hm : Antitone (fun y => L y - r y) := by
    intro y z hyz
    have hh := h.anti hyz
    change L z - (-(s * z + b) * s) ≤ L y - (-(s * y + b) * s)
    change L z + s ^ 2 * z ≤ L y + s ^ 2 * y at hh
    linarith only [hh]
  have hg (y : ℝ) : 0 < g y := pdf_pos _
  let A := (f x / g x) / s
  have heq (y : ℝ) : A * (pdf (s * y + b) * s) = f x / g x * g y := by
    unfold A
    change f x / g x / s * (g y * s) = f x / g x * g y
    rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hs.ne']
  refine ⟨b, A, div_pos (div_pos (h.positive _) (hg _)) hs, ?_, ?_⟩
  · rw [heq, div_mul_cancel₀ _ (hg x).ne']
  intro y
  rw [heq, ← div_le_iff₀ (hg y)]
  exact ratio_peak h.positive hg h.score hd he hm y

theorem Curvature.compare_tails (h : Curvature P f L s) {b A : ℝ}
    (henv : ∀ y, f y ≤ A * (pdf (s * y + b) * s)) (x : ℝ) :
    P x ≤ A * cdf (s * x + b) ∧ 1 - P x ≤ A * (1 - cdf (s * x + b)) := by
  let D (y : ℝ) := A * cdf (s * y + b) - P y
  have hd (y : ℝ) :
      HasDerivAt D (A * (pdf (s * y + b) * s) - f y) y :=
    (((cdf_deriv _).comp y (affine_deriv s b y)).const_mul A).sub (h.dens y)
  have hm : Monotone D := monotone_of_hasDerivAt_nonneg hd (fun y => sub_nonneg.mpr (henv y))
  have h₁ : Tendsto D atBot (𝓝 (A * 0 - 0)) :=
    ((cdf_atBot.comp (tendsto_atBot_add_const_right _ b
      (tendsto_id.const_mul_atBot h.pos))).const_mul A).sub h.left
  have h₂ : Tendsto D atTop (𝓝 (A * 1 - 1)) :=
    ((cdf_atTop.comp (tendsto_atTop_add_const_right _ b
      (tendsto_id.const_mul_atTop h.pos))).const_mul A).sub h.right
  have hl := hm.le_of_tendsto h₁ x
  have hr := hm.ge_of_tendsto h₂ x
  unfold D at hl hr
  constructor <;> linarith

theorem Curvature.density (h : Curvature P f L s) (x : ℝ) : s * iso (P x) ≤ f x := by
  obtain ⟨b,A,hA,heq,henv⟩ := h.envelope x
  obtain ⟨hl,hr⟩ := h.compare_tails henv x
  let a := cdf (s * x + b) - A⁻¹ * P x
  have h₁ : 0 ≤ a := by
    unfold a
    rw [sub_nonneg, inv_mul_eq_div, div_le_iff₀ hA, mul_comm]
    exact hl
  have h₂ : a + A⁻¹ ≤ 1 := by
    unfold a
    field_simp
    linarith
  have hi := iso_affine h₁ (inv_pos.mpr hA) h₂ (h.prob x)
  rw [show a + A⁻¹ * P x = cdf (s * x + b) by unfold a; ring, inv_mul_eq_div,
    div_le_iff₀ hA, iso, iso, quantile_cdf] at hi
  rw [heq, iso]
  exact (mul_le_mul_of_nonneg_left hi h.pos.le).trans_eq (by ring)

theorem Curvature.comparison (h : Curvature P f L s) {x y : ℝ} (hxy : x ≤ y) :
    shift (s * (y - x)) (P x) ≤ P y := by
  have hd (z : ℝ) : HasDerivAt (fun t => quantile (P t) - s * t)
      ((iso (P z))⁻¹ * f z - s) z := by
    have he : HasDerivAt (fun t => s * t) s z := by
      simpa using (hasDerivAt_id' z).const_mul s
    exact ((quantile_deriv (h.prob z)).comp z (h.dens z)).sub he
  have hm : Monotone (fun t => quantile (P t) - s * t) := by
    apply monotone_of_hasDerivAt_nonneg hd
    intro z
    change 0 ≤ (iso (P z))⁻¹ * f z - s
    rw [sub_nonneg, inv_mul_eq_div, le_div_iff₀ (iso_pos _)]
    exact h.density z
  rw [shift_eq _ (h.prob x)]
  apply le_trans _ (cdf_quantile (h.prob y)).le
  apply cdf_strict.monotone
  have hw := hm hxy
  change quantile (P x) - s*x ≤ quantile (P y) - s*y at hw
  linarith

variable {α : Type*} {S : Finset α} {z : α → ℝ}

/-- Uniform mixture of equal-variance normal distributions. -/
def mix (S : Finset α) (z : α → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ S, cdf (x + z i)) / S.card

/-- The zeroth, first and second unnormalized moments under a density tilt. -/
def mass (S : Finset α) (z : α → ℝ) (x : ℝ) :=
  ∑ i ∈ S, pdf (x + z i)

def first (S : Finset α) (z : α → ℝ) (x : ℝ) :=
  ∑ i ∈ S, z i * pdf (x + z i)

def second (S : Finset α) (z : α → ℝ) (x : ℝ) :=
  ∑ i ∈ S, z i ^ 2 * pdf (x + z i)

/-- At every tilt, the weighted variance is at most 1 - s². -/
def VarianceBound (S : Finset α) (z : α → ℝ) (s : ℝ) : Prop :=
  ∀ x, second S z x * mass S z x - first S z x ^ 2 ≤ (1 - s ^ 2) * mass S z x ^ 2

theorem mass_pos (hs : S.Nonempty) (z : α → ℝ) (x : ℝ) : 0 < mass S z x :=
  sum_pos (fun _ _ => pdf_pos _) hs

theorem mix_prob (hs : S.Nonempty) (z : α → ℝ) (x : ℝ) :
    mix S z x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  refine ⟨div_pos (sum_pos (fun _ _ => cdf_pos _) hs) hn, (div_lt_one hn).mpr ?_⟩
  have hh : (∑ i ∈ S, cdf (x + z i)) < ∑ _i ∈ S, (1 : ℝ) :=
    sum_lt_sum_of_nonempty hs (fun _ _ => cdf_lt_one _)
  simpa using hh

theorem mix_deriv (S : Finset α) (z : α → ℝ) (x : ℝ) :
    HasDerivAt (mix S z) (mass S z x / S.card) x := by
  have hh : HasDerivAt (fun y => ∑ i ∈ S, cdf (y + z i)) (mass S z x) x :=
    HasDerivAt.fun_sum (A := fun i y => cdf (y + z i))
      (A' := fun i => pdf (x + z i)) (u := S)
      (fun i _ => (cdf_deriv (x + z i)).comp_add_const x (z i))
  exact hh.div_const _

theorem mass_deriv (S : Finset α) (z : α → ℝ) (x : ℝ) :
    HasDerivAt (mass S z) (-x * mass S z x - first S z x) x := by
  have he : -x * mass S z x - first S z x =
      ∑ i ∈ S, -(x + z i) * pdf (x + z i) := by
    rw [mass, first, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  exact HasDerivAt.fun_sum (A := fun i y => pdf (y + z i))
    (fun i _ => (pdf_deriv (x + z i)).comp_add_const x (z i))

theorem first_deriv (S : Finset α) (z : α → ℝ) (x : ℝ) :
    HasDerivAt (first S z) (-x * first S z x - second S z x) x := by
  have he : -x * first S z x - second S z x =
      ∑ i ∈ S, z i * (-(x + z i) * pdf (x + z i)) := by
    rw [first, second, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  exact HasDerivAt.fun_sum (A := fun i y => z i * pdf (y + z i))
    (fun i _ => ((pdf_deriv (x + z i)).comp_add_const x (z i)).const_mul _)

theorem VarianceBound.curvature (hv : VarianceBound S z s) (hs : S.Nonempty)
    (hpos : 0 < s) :
    Curvature (mix S z) (fun x => mass S z x / S.card)
      (fun x => -x - first S z x / mass S z x) s := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  refine ⟨hpos, mix_prob hs z, ?_, ?_, mix_deriv S z, fun x => div_pos (mass_pos hs z x) hn,
    ?_, ?_⟩
  · have h₁ : Tendsto (fun x => ∑ i ∈ S, cdf (x + z i)) atBot (𝓝 (∑ _i ∈ S, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ => cdf_atBot.comp (tendsto_atBot_add_const_right _ (z i) tendsto_id)
    change Tendsto (fun x => (∑ i ∈ S, cdf (x + z i)) / S.card) atBot (𝓝 0)
    simpa only [sum_const_zero, zero_div] using h₁.div_const (S.card : ℝ)
  · have h₂ : Tendsto (fun x => ∑ i ∈ S, cdf (x + z i)) atTop (𝓝 (∑ _i ∈ S, (1 : ℝ))) :=
      tendsto_finsetSum _ fun i _ => cdf_atTop.comp (tendsto_atTop_add_const_right _ (z i) tendsto_id)
    change Tendsto (fun x => (∑ i ∈ S, cdf (x + z i)) / S.card) atTop (𝓝 1)
    simpa only [sum_const, nsmul_eq_mul, mul_one, div_self hn.ne'] using
      h₂.div_const (S.card : ℝ)
  · intro x
    have hm := mass_pos hs z x
    convert! (mass_deriv S z x).div_const (S.card : ℝ) using 1
    field_simp <;> ring
  have hd (x : ℝ) : HasDerivAt (fun t => -t - first S z t / mass S z t + s ^ 2 * t)
      (-1 - ((-x * first S z x - second S z x) * mass S z x -
        first S z x * (-x * mass S z x - first S z x)) / mass S z x ^ 2 + s ^ 2) x := by
    have he : HasDerivAt (fun t => s ^ 2 * t) (s ^ 2) x := by
      simpa using ((hasDerivAt_id' x).const_mul (s ^ 2))
    exact ((hasDerivAt_id' x).neg.sub ((first_deriv S z x).fun_div (mass_deriv S z x)
      (mass_pos hs z x).ne')).add he
  refine antitone_of_hasDerivAt_nonpos hd ?_
  intro x
  change -1 - ((-x * first S z x - second S z x) * mass S z x -
    first S z x * (-x * mass S z x - first S z x)) / mass S z x ^ 2 + s ^ 2 ≤ 0
  have hm := mass_pos hs z x
  field_simp
  linarith only [hv x]

theorem VarianceBound.comparison (hv : VarianceBound S z s) (hs : S.Nonempty)
    (hpos : 0 < s) {x y : ℝ} (hxy : x ≤ y) :
    shift (s * (y - x)) (mix S z x) ≤ mix S z y :=
  (hv.curvature hs hpos).comparison hxy

end

/-! ## Clipping at a binary or base-four digit -/

open Finset
variable {α β : Type*} {S : Finset α} {T : Finset β} {s d : ℝ}
  {c : α → α → ℝ} {z : α → ℝ}

theorem variance_interval (hs : S.Nonempty) {a b : ℝ}
    (hz : ∀ i ∈ S, z i ∈ Set.Icc a b)
    (hb : (b - a) ^ 2 ≤ 4 * (1 - s ^ 2)) : VarianceBound S z s := by
  intro x
  have hm := mass_pos hs z x
  have hu : second S z x ≤ (a + b) * first S z x - a * b * mass S z x := by
    unfold second first mass
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have h := mul_nonneg (sub_nonneg.mpr (hz i hi).1) (sub_nonneg.mpr (hz i hi).2)
    linarith only [mul_nonneg h (pdf_pos (x + z i)).le]
  linarith only [mul_le_mul_of_nonneg_right hu hm.le,
    mul_le_mul_of_nonneg_right hb (sq_nonneg (mass S z x)),
    sq_nonneg (2 * first S z x - (a + b) * mass S z x)]

/-- Triangle costs keep the clipped locations in the tested region. -/
structure DigitBound (S : Finset α) (c : α → α → ℝ) (s : ℝ) : Prop where
  nonempty : S.Nonempty
  positive : 0 < s
  diagonal : ∀ i ∈ S, c i i = 0
  triangle : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, c i k ≤ c i j + c j k
  variance : ∀ z : α → ℝ, (∀ i ∈ S, ∀ j ∈ S, z i - z j ≤ c i j) → VarianceBound S z s

theorem DigitBound.of_range (hs : S.Nonempty) (hpos : 0 < s)
    (hdiag : ∀ i ∈ S, c i i = 0)
    (htri : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, c i k ≤ c i j + c j k)
    {D : ℝ} (hD : ∀ i ∈ S, ∀ j ∈ S, c i j ≤ D)
    (hb : D ^ 2 ≤ 4 * (1 - s ^ 2)) : DigitBound S c s := by
  refine ⟨hs,hpos,hdiag,htri,?_⟩
  intro z hz
  obtain ⟨j,hj,hmin⟩ := exists_min_image S z hs
  apply variance_interval (a := z j) (b := z j + D) hs
  · intro i hi
    exact ⟨hmin i hi, by linarith only [hz i hi j hj, hD i hi j hj]⟩
  simpa using hb

private theorem DigitBound.clip (h : DigitBound S c s) {p q : α → ℝ}
    (hp : ∀ i ∈ S, p i < 1) (hp' : ∃ i ∈ S, 0 < p i)
    (hpq : ∀ i ∈ S, ∀ j ∈ S, shift (d - c i j) (p i) ≤ q j) :
    ∃ z : α → ℝ, VarianceBound S z s ∧ (∀ i ∈ S, p i ≤ cdf (z i)) ∧
      ∀ j ∈ S, cdf (d + z j) ≤ q j := by
  let A := S.filter fun i => 0 < p i
  obtain ⟨i₀, hi₀, hp₀⟩ := hp'
  have hA : A.Nonempty := ⟨i₀, mem_filter.mpr ⟨hi₀,hp₀⟩⟩
  have hh (j : α) : ∃ a ∈ A, ∀ i ∈ A, quantile (p i) - c i j ≤ quantile (p a) - c a j :=
    exists_max_image A (fun i => quantile (p i) - c i j) hA
  choose a ha hm using hh
  let z (j : α) := quantile (p (a j)) - c (a j) j
  refine ⟨z, h.variance z ?_, ?_, ?_⟩
  · intro i hi j hj
    have h₁ := hm j (a i) (ha i)
    have h₂ := h.triangle _ (mem_filter.mp (ha i)).1 i hi j hj
    unfold z
    linarith only [h₁,h₂]
  · intro i hi
    by_cases hpi : 0 < p i
    · have he := hm i i (mem_filter.mpr ⟨hi,hpi⟩)
      rw [h.diagonal _ hi, sub_zero] at he
      exact (cdf_quantile ⟨hpi, hp i hi⟩).ge.trans (cdf_strict.monotone he)
    exact (le_of_not_gt hpi).trans (cdf_pos _).le
  intro j hj
  obtain ⟨ha₁,ha₂⟩ := mem_filter.mp (ha j)
  have hh' := hpq (a j) ha₁ j hj
  rw [shift_eq _ ⟨ha₂,hp _ ha₁⟩] at hh'
  rw [show d + z j = quantile (p (a j)) + (d - c (a j) j) by unfold z; ring]
  exact hh'

theorem DigitBound.compare (h : DigitBound S c s) (hd : 0 ≤ d) {p q : α → ℝ}
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j ∈ S, 0 ≤ q j)
    (hpq : ∀ i ∈ S, ∀ j ∈ S, shift (d - c i j) (p i) ≤ q j) :
    shift (s * d) ((∑ i ∈ S, p i) / S.card) ≤ (∑ j ∈ S, q j) / S.card := by
  have hs := h.nonempty
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hu : (∑ i ∈ S, p i) / S.card ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sum_nonneg fun _ hi => (hp _ hi).1) hn.le, (div_le_one hn).mpr ?_⟩
    simpa using sum_le_sum (s := S) (f := p) (g := fun _ => (1 : ℝ)) (fun i hi => (hp i hi).2)
  by_cases hfull : ∃ i ∈ S, p i = 1
  · obtain ⟨i,hi,hpi⟩ := hfull
    apply (shift_mem (s*d) hu).2.trans
    rw [le_div_iff₀ hn, one_mul]
    have hq' (j : α) (hj : j ∈ S) : 1 ≤ q j := by simpa [hpi] using hpq i hi j hj
    simpa using sum_le_sum hq'
  have hp' (i : α) (hi : i ∈ S) : p i < 1 :=
    lt_of_le_of_ne (hp _ hi).2 (fun he => hfull ⟨i,hi,he⟩)
  by_cases hpos : ∃ i ∈ S, 0 < p i
  · obtain ⟨z,hz,hl,hr⟩ := h.clip hp' hpos hpq
    calc
      _ ≤ shift (s*d) (mix S z 0) := by
        apply shift_mono _ hu (Set.Ioo_subset_Icc_self (mix_prob hs z 0))
        simpa only [mix, zero_add] using div_le_div_of_nonneg_right (sum_le_sum hl) hn.le
      _ ≤ mix S z d := by simpa only [sub_zero] using hz.comparison hs h.positive hd
      _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum hr) hn.le
  have he : ∑ i ∈ S, p i = 0 := sum_eq_zero fun i hi =>
    le_antisymm (le_of_not_gt (fun ht => hpos ⟨i,hi,ht⟩)) (hp _ hi).1
  rw [he, zero_div, shift_zero]
  exact div_nonneg (sum_nonneg hq) hn.le

/-- One digit, with a separate high relation for each allowed move. -/
theorem DigitBound.product (h : DigitBound S c s) (ht : T.Nonempty) (hd : 0 ≤ d)
    {H : α → α → β → β → Prop}
    (hh : ∀ i ∈ S, ∀ j ∈ S, Expands (shift (d - c i j)) T (H i j)) :
    Expands (shift (s*d)) (S ×ˢ T) (fun x y => H x.1 y.1 x.2 y.2) := by
  classical
  have hn : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr ht
  intro U hu V hv hUV
  rw [fiber_mean hu, fiber_mean hv]
  refine h.compare hd (fun _ _ => ⟨by positivity, (div_le_one hn).mpr
    (Nat.cast_le.mpr (card_filter_le _ _))⟩) (fun _ _ => by positivity) ?_
  intro i hi j hj
  apply hh i hi j hj _ (filter_subset _ _) _ (filter_subset _ _)
  intro x hx y hy hxy
  exact mem_filter.mpr ⟨hy, hUV (i,x) (mem_filter.mp hx).2 (j,y)
    (mem_product.mpr ⟨hj,hy⟩) hxy⟩

end CollatzLocal.Narrow.Gauss
end
