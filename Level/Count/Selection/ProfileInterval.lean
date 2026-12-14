module

public import Level.Count.Selection.ProfileBase
public import Level.Count.Selection.ProfileCDF
public import Mathlib.Analysis.Convex.Deriv

/-!
# The translated standard normal profile

Conjugating translation by the normal CDF gives an increasing bijection
of the unit interval fixing both endpoints. Its derivative decreases for
a nonnegative translation.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

noncomputable section
open Set Filter
open scoped Topology

/-- The shift by c in normal quantiles, fixing both endpoints. -/
def shift (c p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then cdf (quantile p + c) else p

@[simp] theorem shift_zero (c : ℝ) : shift c 0 = 0 := by simp [shift]

@[simp] theorem shift_one (c : ℝ) : shift c 1 = 1 := by simp [shift]

theorem shift_eq (c : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    shift c p = cdf (quantile p + c) := if_pos hp

@[simp] theorem shift_cdf (c x : ℝ) : shift c (cdf x) = cdf (x + c) := by
  rw [shift_eq _ (cdf_mem x), quantile_cdf]

theorem unit_cases {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    p = 0 ∨ p = 1 ∨ ∃ x, p = cdf x := by
  rcases hp.1.eq_or_lt with h|h
  · exact .inl h.symm
  rcases hp.2.eq_or_lt with h'|h'
  · exact .inr (.inl h')
  exact .inr (.inr ⟨quantile p, (cdf_quantile ⟨h, h'⟩).symm⟩)

theorem shift_mem (c : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    shift c p ∈ Icc (0 : ℝ) 1 := by
  rcases unit_cases hp with rfl | rfl | ⟨x,rfl⟩
  · simpa using hp
  · simpa using hp
  rw [shift_cdf]
  exact Ioo_subset_Icc_self (cdf_mem _)

theorem shift_strict (c : ℝ) : StrictMonoOn (shift c) (Icc 0 1) := by
  intro p hp q hq h
  rcases unit_cases hp with rfl | rfl | ⟨x,rfl⟩
  · rcases unit_cases hq with rfl | rfl | ⟨y,rfl⟩
    · exact (lt_irrefl _ h).elim
    · simpa using h
    rw [shift_zero, shift_cdf]
    exact cdf_pos _
  · exact (not_lt_of_ge hq.2 h).elim
  rcases unit_cases hq with rfl | rfl | ⟨y,rfl⟩
  · exact (not_lt_of_ge hp.1 h).elim
  · rw [shift_cdf, shift_one]
    exact cdf_lt_one _
  rw [shift_cdf, shift_cdf]
  exact cdf_strict (add_lt_add_left (cdf_strict.lt_iff_lt.mp h) c)

theorem shift_mono (c : ℝ) : MonotoneOn (shift c) (Icc 0 1) :=
  (shift_strict c).monotoneOn

theorem shift_le {c d : ℝ} (hcd : c ≤ d) (p : ℝ) : shift c p ≤ shift d p := by
  unfold shift
  split
  · exact cdf_strict.monotone (add_le_add_right hcd _)
  exact le_rfl

@[simp] theorem zero_shift (p : ℝ) : shift 0 p = p := by
  unfold shift
  split
  · rename_i hp
    rw [add_zero, cdf_quantile hp]
  rfl

theorem le_shift {c : ℝ} (hc : 0 ≤ c) (p : ℝ) : p ≤ shift c p :=
  (zero_shift p).symm.le.trans (shift_le hc p)

theorem shift_comp (c d : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    shift c (shift d p) = shift (d + c) p := by
  rcases unit_cases hp with rfl | rfl | ⟨x,rfl⟩ <;> simp [add_assoc]

theorem shift_compl (c : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    shift c (1 - p) = 1 - shift (-c) p := by
  rcases unit_cases hp with rfl | rfl | ⟨x,rfl⟩
  · simp
  · simp
  rw [← cdf_neg x, shift_cdf, shift_cdf, ← cdf_neg, show -x + c = -(x + -c) by ring]

theorem shift_continuous (c : ℝ) : ContinuousOn (shift c) (Icc 0 1) := by
  let f (p : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 := ⟨shift c p, shift_mem _ p.property⟩
  have hf : Monotone f := fun p q hpq => shift_mono c p.property q.property hpq
  have hs : Function.Surjective f := by
    intro p
    refine ⟨⟨shift (-c) p, shift_mem _ p.property⟩, Subtype.ext ?_⟩
    change shift c (shift (-c) p) = p
    rw [shift_comp _ _ p.property, neg_add_cancel, zero_shift]
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (hf.continuous_of_surjective hs))

theorem pdf_shift (x c : ℝ) :
    pdf (x + c) = Real.exp (-c * x - c ^ 2 / 2) * pdf x := by
  rw [pdf_eq, pdf_eq, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem shift_deriv (c : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (shift c) (Real.exp (-c * quantile p - c ^ 2 / 2)) p := by
  have h := (cdf_deriv (quantile p + c)).comp p ((quantile_deriv hp).add_const c)
  rw [pdf_shift, mul_inv_cancel_right₀ (pdf_pos _).ne'] at h
  exact h.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hp).mono fun _ hx => shift_eq c hx)

theorem shift_concave {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Icc 0 1) (shift c) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) (shift_continuous c) ?_ ?_
  · rw [interior_Icc]
    exact fun _ hp => (shift_deriv c hp).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro p hp q hq hpq
  rw [(shift_deriv c hp).deriv, (shift_deriv c hq).deriv, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (quantile_strict.monotoneOn hp hq hpq) hc
  linarith

/-!
## Subinterval comparison

The normal density in probability coordinates is concave. Hence the gap
between a quantile and that of its affine image increases. Cauchy's mean
value theorem on each side of a cut compares the average slope ratios.
-/

/-- Density in probability coordinates, used on the open unit interval. -/
def iso (p : ℝ) := pdf (quantile p)

theorem iso_pos (p : ℝ) : 0 < iso p := pdf_pos _

theorem iso_deriv {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt iso (-quantile p) p := by
  have h := (pdf_deriv _).comp p (quantile_deriv hp)
  rw [mul_assoc, mul_inv_cancel₀ (pdf_pos _).ne', mul_one] at h
  exact h

theorem iso_concave : ConcaveOn ℝ (Ioo 0 1) iso := by
  have hd : DifferentiableOn ℝ iso (Ioo 0 1) := fun _ hp =>
    (iso_deriv hp).differentiableAt.differentiableWithinAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioo _ _) hd.continuousOn
    (hd.mono interior_subset) ?_
  rw [isOpen_Ioo.interior_eq]
  intro p hp q hq hpq
  rw [(iso_deriv hp).deriv, (iso_deriv hq).deriv, neg_le_neg_iff]
  exact quantile_strict.monotoneOn hp hq hpq

variable {a w t c : ℝ}

private theorem inside (ha : 0 ≤ a) (hw : 0 < w) (hb : a + w ≤ 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : a + w * t ∈ Ioo (0 : ℝ) 1 :=
  ⟨add_pos_of_nonneg_of_pos ha (mul_pos hw ht.1),
    (add_lt_add_right (mul_lt_of_lt_one_right hw ht.2) a).trans_le hb⟩

/-- Use a slightly smaller weight in the open interval. This treats
subintervals meeting either endpoint without evaluating its quantile. -/
theorem iso_affine (ha : 0 ≤ a) (hw : 0 < w) (hb : a + w ≤ 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : w * iso t ≤ iso (a + w * t) := by
  by_contra! h
  have hi := iso_pos t
  obtain ⟨v,h₁,h₂⟩ := exists_between ((div_lt_iff₀ hi).mpr h)
  have hv : 0 < v := (div_pos (iso_pos _) hi).trans h₁
  have hv' : 0 < 1 - v := by linarith
  let x := (a + (w - v) * t) / (1 - v)
  have hx : x ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (add_pos_of_nonneg_of_pos ha (mul_pos (sub_pos.mpr h₂) ht.1)) hv',
      (div_lt_one hv').mpr ?_⟩
    linarith [mul_lt_of_lt_one_right (sub_pos.mpr h₂) ht.2]
  have hc := iso_concave.2 ht hx hv.le hv'.le (by ring)
  simp only [smul_eq_mul] at hc
  have he : v * t + (1 - v) * x = a + w * t := by
    unfold x
    rw [mul_div_cancel₀ _ hv'.ne']
    ring
  rw [he] at hc
  exact (not_lt_of_ge ((le_add_of_nonneg_right (mul_pos hv' (iso_pos x)).le).trans hc))
    ((div_lt_iff₀ hi).mp h₁)

theorem quantile_gap_mono (ha : 0 ≤ a) (hw : 0 < w) (hb : a + w ≤ 1) :
    MonotoneOn (fun t => quantile t - quantile (a + w * t)) (Ioo 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t => quantile t - quantile (a + w * t))
        ((iso x)⁻¹ - (iso (a + w * x))⁻¹ * w) x := by
    have h : HasDerivAt (fun t => a + w * t) w x := by
      simpa using ((hasDerivAt_id' x).const_mul w).const_add a
    exact (quantile_deriv hx).sub ((quantile_deriv (inside ha hw hb hx)).comp x h)
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have h := interior_subset hx
  rw [(hd x h).deriv, sub_nonneg, inv_mul_eq_div, ← one_div,
      div_le_div_iff₀ (iso_pos _) (iso_pos _), one_mul]
  exact iso_affine ha hw hb h

private theorem ratio_comparison {f g d r : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hf' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (r x * d x) x)
    (hg' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (d x) x)
    (hd : ∀ x, 0 < d x) (hr : MonotoneOn r (Ioo 0 1)) (h₀ : g 0 = 0) (h₁ : g 1 = 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hm : g t ∈ Icc (0 : ℝ) 1) :
    f t ≤ f 0 + g t * (f 1 - f 0) := by
  have he {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y) :
      ∃ z ∈ Ioo x y, (g y - g x) * r z = f y - f x := by
    have hcc : Icc x y ⊆ Icc 0 1 := Icc_subset_Icc hx hy
    have hoo : Ioo x y ⊆ Ioo 0 1 := Ioo_subset_Ioo hx hy
    obtain ⟨z,hz,heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun z => r z * d z)
      hxy (hf.mono hcc) (fun z h => hf' z (hoo h)) g d (hg.mono hcc)
      (fun z h => hg' z (hoo h))
    rw [← mul_assoc] at heq
    exact ⟨z, hz, mul_right_cancel₀ (hd z).ne' heq⟩
  obtain ⟨u,hu,heu⟩ := he le_rfl ht.2.le ht.1
  obtain ⟨v,hv,hev⟩ := he ht.1.le le_rfl ht.2
  rw [h₀, sub_zero] at heu
  rw [h₁] at hev
  have huv := hr ⟨hu.1, hu.2.trans ht.2⟩ ⟨ht.1.trans hv.1, hv.2⟩ (hu.2.trans hv.1).le
  have hgap := mul_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr hm.2)) (sub_nonneg.mpr huv)
  linarith only [heu, congrArg (fun z => g t * z) heu, congrArg (fun z => g t * z) hev, hgap]

theorem shift_interval (hc : 0 ≤ c) {b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    shift c (a + (b - a) * t) ≤ shift c a + shift c t * (shift c b - shift c a) := by
  rcases hab.eq_or_lt with he|hab
  · simp [he]
  rcases ht.1.eq_or_lt with h₀|h₀
  · simp [← h₀]
  rcases ht.2.eq_or_lt with h₁|h₁
  · simp [h₁]
  let w := b - a
  have hw : 0 < w := sub_pos.mpr hab
  have he : a + w = b := by unfold w; ring
  have hb' := he.le.trans hb
  let A (x : ℝ) := a + w * x
  let d (x : ℝ) := Real.exp (-c * quantile x - c ^ 2 / 2)
  let r (x : ℝ) := w * Real.exp (c * (quantile x - quantile (A x)))
  have hr : MonotoneOn r (Ioo 0 1) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (quantile_gap_mono ha hw hb' hx hy hxy) hc)) hw.le
  have hA : MapsTo A (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨add_nonneg ha (mul_nonneg hw.le hx.1),
      (add_le_add_right (mul_le_of_le_one_right hw.le hx.2) a).trans hb'⟩
  have hcomp : ContinuousOn (shift c ∘ A) (Icc 0 1) :=
    (shift_continuous c).comp (by unfold A; fun_prop) hA
  have hder (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (shift c ∘ A) (r x * d x) x := by
    have ha' : HasDerivAt A w x := by
      simpa [A] using ((hasDerivAt_id' x).const_mul w).const_add a
    have he' : r x * d x = Real.exp (-c * quantile (A x) - c ^ 2 / 2) * w := by
      unfold r d
      rw [mul_assoc, ← Real.exp_add, mul_comm w]
      congr 2
      ring
    rw [he']
    exact (shift_deriv c (inside ha hw hb' hx)).comp x ha'
  have hr' := ratio_comparison (d := d) (r := r) hcomp (shift_continuous c)
    hder (fun _ hx => shift_deriv c hx) (fun _ => Real.exp_pos _) hr (shift_zero c) (shift_one c)
    ⟨h₀,h₁⟩ (shift_mem c ht)
  simpa only [Function.comp_apply, A, mul_zero, add_zero, mul_one, he] using hr'

theorem shift_shape (hc : 0 ≤ c) : Shape (shift c) where
  zero := shift_zero c
  one := shift_one c
  mono := shift_mono c
  concave := shift_concave hc
  interval := shift_interval hc

end
end CollatzLocal.Narrow.Gauss
end
