module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.LinearCombination

/-!
# A maximum principle for two smoothed histograms

For normal quantiles A and B, compare B(s,x+s u) with A(s,x)+v,
allowing every direction (u,v) in a disk. At an interior spatial
minimum, rotation gives u = -s v Bₓ. The flow equation then rules
out a negative minimum away from the terminal boundary.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.Disk

open Set Filter
open scoped Topology

private theorem deriv_right {f : ℝ → ℝ} {d x : ℝ}
    (hh : ∀ᶠ y in 𝓝[>] x, f x ≤ f y) (hd : HasDerivAt f d x) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin, hh] with y hy he
  exact (slope_nonneg_iff_of_le (show x < y from hy).le).mpr he

private theorem second_nonneg {f g : ℝ → ℝ} {d x : ℝ} (h : IsLocalMin f x)
    (hg : ∀ y, HasDerivAt f (g y) y) (hd : HasDerivAt g d x) : 0 ≤ d := by
  have hz := h.hasDerivAt_eq_zero (hg x)
  by_contra! hn
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually (gt_mem_nhds hn)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  have hl : ∀ᶠ y in 𝓝[>] x, f x ≤ f y := Eventually.filter_mono nhdsWithin_le_nhds h
  obtain ⟨y,hy,he⟩ := ((show ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x b from Ioo_mem_nhdsGT hb).and hl).exists
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  obtain ⟨z,hz',he'⟩ := exists_hasDerivAt_eq_slope f g hy.1 hc.continuousOn (fun z _ => hg z)
  have hn' := (slope_neg_iff_of_le hz'.1.le).mp (hb' ⟨hz'.1,hz'.2.trans hy.2⟩)
  rw [hz, he'] at hn'
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr he) (sub_pos.mpr hy.1).le)) hn'

/-- Quantiles of heat extensions, parametrized by remaining variance 1-s². -/
structure Flow (A D K : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) (Ioo (-1) 1 ×ˢ univ)
  space : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x, HasDerivAt (A s) (D s x) x
  second : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x, HasDerivAt (D s) (K s x) x
  along : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x u,
    let y := x + s * u
    HasDerivAt (fun t => A t (x + t * u))
      (s * (A s y * D s y ^ 2 - K s y) + u * D s y) s

variable {A B D E K L : ℝ → ℝ → ℝ} {s x u v ε : ℝ}

private theorem rotate (hB : Flow B E L) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (h : ∀ p q : ℝ, p ^ 2 + q ^ 2 = u ^ 2 + v ^ 2 →
      B s (x + s * u) - v ≤ B s (x + s * p) - q) :
    s * v * E s (x + s * u) + u = 0 := by
  let p (t : ℝ) := u * Real.cos t + v * Real.sin t
  let q (t : ℝ) := v * Real.cos t - u * Real.sin t
  have hmin : IsLocalMin (fun t => B s (x + s * p t) - q t) 0 := by
    refine Eventually.of_forall fun t => ?_
    have he : p t ^ 2 + q t ^ 2 = u ^ 2 + v ^ 2 := by
      unfold p q
      linear_combination (u^2 + v^2) * Real.sin_sq_add_cos_sq t
    simpa only [show p 0 = u by simp [p], show q 0 = v by simp [q]] using h _ _ he
  have hp : HasDerivAt p v 0 := by
    simpa [p] using! ((Real.hasDerivAt_cos 0).const_mul u).add ((Real.hasDerivAt_sin 0).const_mul v)
  have hq : HasDerivAt q (-u) 0 := by
    simpa [q] using! ((Real.hasDerivAt_cos 0).const_mul v).sub ((Real.hasDerivAt_sin 0).const_mul u)
  have hd := ((hB.space s hs (x + s * p 0)).comp 0 ((hp.const_mul s).const_add x)).sub hq
  have hz := hmin.hasDerivAt_eq_zero hd
  rw [show p 0 = u by simp [p], sub_neg_eq_add, mul_comm _ (s * v)] at hz
  exact hz

private theorem no_negative_min (hA : Flow A D K) (hB : Flow B E L)
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hs' : 0 ≤ s) (hε : 0 < ε)
    (hneg : B s (x + s * u) - A s x - v ≤ 0)
    (hspace : IsLocalMin (fun y => B s (y + s * u) - A s y) x)
    (hrot : ∀ p q : ℝ, p ^ 2 + q ^ 2 = u ^ 2 + v ^ 2 →
      B s (x + s * u) - v ≤ B s (x + s * p) - q)
    (htime : ∀ᶠ t in 𝓝[>] s,
      B s (x + s * u) - A s x - ε * s ≤ B t (x + t * u) - A t x - ε * t) : False := by
  have h₁ (y : ℝ) : HasDerivAt (fun z => B s (z + s*u) - A s z)
      (E s (y+s*u) - D s y) y :=
    ((hB.space s hs _).comp_add_const y (s*u)).sub (hA.space s hs _)
  have h₂ : HasDerivAt (fun y => E s (y+s*u) - D s y) (L s (x+s*u) - K s x) x :=
    ((hB.second s hs _).comp_add_const x (s*u)).sub (hA.second s hs _)
  have hD := sub_eq_zero.mp (hspace.hasDerivAt_eq_zero (h₁ x))
  have hK := second_nonneg hspace h₁ h₂
  have hE := rotate hB hs hrot
  have ha : HasDerivAt (fun t => A t x) (s * (A s x * D s x ^ 2 - K s x)) s := by
    simpa only [mul_zero, add_zero, zero_mul] using hA.along s hs x 0
  have hd := ((hB.along s hs x u).sub ha).sub ((hasDerivAt_id' s).const_mul ε)
  have h₀ := deriv_right (f := fun t => B t (x + t * u) - A t x - ε*t) htime hd
  rw [← hD] at h₀
  have h₃ := mul_nonpos_of_nonpos_of_nonneg hneg
    (mul_nonneg hs' (sq_nonneg (E s (x+s*u))))
  have h₄ := congrArg (fun z => z * E s (x+s*u)) hE
  linarith only [h₀,h₃,h₄,mul_nonneg hs' hK,hε]

private def disk (r : ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2}

private theorem disk_compact {r : ℝ} (hr : 0 ≤ r) : IsCompact (disk r) := by
  have hc : IsClosed (disk r) := isClosed_le
    (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (g := fun _ => r ^ 2) (by fun_prop) continuous_const
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
    (show disk r ⊆ Icc (-r) r ×ˢ Icc (-r) r from ?_)
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 at hp
  constructor
  · exact ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩
  exact ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩

/-- Comparison at the origin from comparisons near the terminal time
and outside a bounded spatial interval. -/
theorem Flow.origin (hA : Flow A D K) (hB : Flow B E L)
    {r M S : ℝ} (hr : 0 ≤ r) (hM : 0 < M) (hS : S ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hbd : ∀ t ∈ Icc 0 S, ∀ y : ℝ, ∀ p q : ℝ, p ^ 2 + q ^ 2 ≤ r ^ 2 →
      (t = S ∨ y = -M ∨ y = M) →
      0 ≤ B t (y + t * p) - A t y - q + ε) :
    0 ≤ B 0 0 - A 0 0 - r + 2 * ε := by
  let box := Icc 0 S ×ˢ (Icc (-M) M ×ˢ disk r)
  let W (z : ℝ × ℝ × ℝ × ℝ) :=
    B z.1 (z.2.1 + z.1 * z.2.2.1) - A z.1 z.2.1 - z.2.2.2 + ε * (2 - z.1)
  have ht {t : ℝ} (h : t ∈ Icc 0 S) : t ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(by norm_num : (-1 : ℝ) < 0).trans_le h.1, h.2.trans_lt hS.2⟩
  have hc₁ : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => A z.1 z.2.1) box :=
    hA.cont.comp' (f := fun z : ℝ × ℝ × ℝ × ℝ => (z.1,z.2.1)) (by fun_prop) (fun _ h => ⟨ht h.1, mem_univ _⟩)
  have hc₂ : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => B z.1 (z.2.1 + z.1*z.2.2.1)) box :=
    hB.cont.comp' (f := fun z : ℝ × ℝ × ℝ × ℝ => (z.1,z.2.1 + z.1*z.2.2.1)) (by fun_prop)
      (fun _ h => ⟨ht h.1, mem_univ _⟩)
  have hc : ContinuousOn W box :=
    ((hc₂.sub hc₁).sub (by fun_prop)).add (by fun_prop)
  have hk : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod (disk_compact hr))
  have hz : ((0,0,0,r) : ℝ × ℝ × ℝ × ℝ) ∈ box :=
    ⟨⟨le_rfl,hS.1.le⟩, ⟨neg_nonpos.mpr hM.le,hM.le⟩, by simp [disk]⟩
  obtain ⟨⟨s,x,u,v⟩,⟨hs,hx,huv⟩,hmin⟩ := hk.exists_isMinOn ⟨_,hz⟩ hc
  have h (t : ℝ) (htt : t ∈ Icc 0 S) (y : ℝ) (hy : y ∈ Icc (-M) M)
      (p q : ℝ) (hpq : p ^ 2 + q ^ 2 ≤ r ^ 2) :
      B s (x + s * u) - A s x - v + ε * (2 - s) ≤
        B t (y + t * p) - A t y - q + ε * (2 - t) :=
    isMinOn_iff.mp hmin (t,y,p,q) ⟨htt,hy,hpq⟩
  change u ^ 2 + v ^ 2 ≤ r ^ 2 at huv
  by_contra! hn
  have h₀ := isMinOn_iff.mp hmin (0,0,0,r) hz
  simp only [W, zero_mul, add_zero, sub_zero] at h₀
  have hneg : B s (x+s*u) - A s x - v + ε < 0 := by
    linarith only [h₀, hn, mul_pos hε (sub_pos.mpr (ht hs).2)]
  have hb : ¬(s = S ∨ x = -M ∨ x = M) := fun hb =>
    (not_le_of_gt hneg) (hbd s hs x u v huv hb)
  have hs₁ : s < S := lt_of_le_of_ne hs.2 (fun he => hb (.inl he))
  have hx₁ : x ∈ Ioo (-M) M :=
    ⟨lt_of_le_of_ne hx.1 (fun he => hb (.inr (.inl he.symm))),
      lt_of_le_of_ne hx.2 (fun he => hb (.inr (.inr he)))⟩
  apply no_negative_min (s := s) (x := x) (u := u) (v := v) hA hB (ht hs) hs.1 hε
    (by linarith only [hneg,hε])
  · apply IsMinOn.isLocalMin (s := Icc (-M) M) _ (Icc_mem_nhds hx₁.1 hx₁.2)
    exact isMinOn_iff.mpr fun y hy => by linarith only [h s hs y hy u v huv]
  · intro p q hpq
    linarith only [h s hs x hx p q (hpq.le.trans huv)]
  filter_upwards [Ioo_mem_nhdsGT hs₁] with t ht'
  linarith only [h t ⟨hs.1.trans ht'.1.le,ht'.2.le⟩ x hx u v huv]

end CollatzLocal.Narrow.Gauss.Disk
end
