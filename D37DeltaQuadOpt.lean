module

public import D37ClipTypes
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip

open Finset Real

set_option linter.unusedSectionVars false
section Max

open Gauss
open scoped Topology

variable {ι : Type} [Fintype ι] [Nonempty ι]

def avg (u : ι → ℝ) := (∑ i, u i) / Fintype.card ι
def defect (t : ℝ) (p q : ι → ℝ) := shift t (avg p) - avg q

structure Feasible (C : ι → ι → ℝ) (p q : ι → ℝ) : Prop where
  pin : ∀ i, p i ∈ Set.Icc (0:ℝ) 1
  pout : ∀ j, q j ∈ Set.Icc (0:ℝ) 1
  edge : ∀ i j, shift (C i j) (p i) ≤ q j

def Peak (C : ι → ι → ℝ) (t : ℝ) (p q : ι → ℝ) : Prop :=
  ∀ r s, Feasible C r s → defect t r s ≤ defect t p q

theorem avg_mem {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    avg p ∈ Set.Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨div_nonneg (sum_nonneg fun i _ => (hp i).1) hn.le, (div_le_one hn).mpr ?_⟩
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s := univ) (fun i _ => (hp i).2))

theorem avg_strict {p q : ι → ℝ} (h : ∀ i, p i ≤ q i) {j : ι} (hj : p j < q j) :
    avg p < avg q := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact div_lt_div_of_pos_right
    (sum_lt_sum (fun i _ => h i) ⟨j,mem_univ _,hj⟩) hn

private abbrev Box (α : Type) :=
  (α → Set.Icc (0:ℝ) 1) × (α → Set.Icc (0:ℝ) 1)

private def inp (p : Box ι) (i : ι) : ℝ := p.1 i
private def outp (p : Box ι) (i : ι) : ℝ := p.2 i

private theorem cont_inp (i : ι) : Continuous (fun p : Box ι => inp p i) :=
  continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
private theorem cont_outp (i : ι) : Continuous (fun p : Box ι => outp p i) :=
  continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)

private theorem cont_defect (t : ℝ) :
    Continuous (fun x : Box ι => defect t (inp x) (outp x)) := by
  have h₁ : Continuous (fun x : Box ι => avg (inp x)) :=
    (continuous_finsetSum _ fun i _ => cont_inp i).div_const _
  have h₂ : Continuous (fun x : Box ι => avg (outp x)) :=
    (continuous_finsetSum _ fun i _ => cont_outp i).div_const _
  exact ((shift_continuous t).comp_continuous h₁
    (fun x => avg_mem (fun i => (x.1 i).property))).sub h₂

theorem attain {C : ι → ι → ℝ} {p q : ι → ℝ} (h : Feasible C p q) (t : ℝ) :
    ∃ x y, Feasible C x y ∧ Peak C t x y ∧ defect t p q ≤ defect t x y := by
  let A := {z : Box ι | ∀ i j, shift (C i j) (inp z i) ≤ outp z j}
  have ha : IsClosed A := by
    simp only [A,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((shift_continuous (C i j)).comp_continuous
        (cont_inp i) (fun z => (z.1 i).property)) (cont_outp j)
  let z : Box ι := (fun i => ⟨p i,h.pin i⟩,fun j => ⟨q j,h.pout j⟩)
  have hz : z ∈ A := h.edge
  obtain ⟨u,hu,hmax⟩ := ha.isCompact.exists_isMaxOn ⟨z,hz⟩ (cont_defect t).continuousOn
  refine ⟨inp u,outp u,⟨fun i => (u.1 i).property,fun j => (u.2 j).property,hu⟩,?_,hmax hz⟩
  intro r s h'
  let z' : Box ι := (fun i => ⟨r i,h'.pin i⟩,fun j => ⟨s j,h'.pout j⟩)
  exact hmax (show z' ∈ A from h'.edge)

variable {C : ι → ι → ℝ} {p q : ι → ℝ} {t : ℝ}

theorem Feasible.reverse (h : Feasible C p q) (i j : ι) :
    p i ≤ shift (-(C i j)) (q j) := by
  have a := shift_mono (-(C i j)) (shift_mem _ (h.pin i)) (h.pout j) (h.edge i j)
  rwa [shift_comp _ _ (h.pin i), add_neg_cancel, zero_shift] at a

theorem active_in (h : Feasible C p q) (hm : Peak C t p q) (i : ι) :
    ∃ j, shift (C i j) (p i) = q j := by
  classical
  obtain ⟨j,_,hj⟩ := exists_min_image (univ : Finset ι)
    (fun k => shift (-(C i k)) (q k)) univ_nonempty
  have hle := h.reverse i j
  rcases hle.eq_or_lt with eq|lt
  · refine ⟨j,?_⟩
    rw [eq,shift_comp _ _ (h.pout j),neg_add_cancel,zero_shift]
  let r k := if k = i then shift (-(C i j)) (q j) else p k
  have hr : Feasible C r q := by
    refine ⟨?_,h.pout,?_⟩
    · intro k
      unfold r
      split
      · exact shift_mem _ (h.pout j)
      · exact h.pin _
    · intro k l
      unfold r
      split
      next e =>
        subst k
        have zz := shift_mono (C i l) (shift_mem _ (h.pout j))
          (shift_mem _ (h.pout l)) (hj l (mem_univ l))
        rwa [shift_comp _ _ (h.pout l),neg_add_cancel,zero_shift] at zz
      next => exact h.edge _ _
  have hg : avg p < avg r := by
    refine avg_strict (j := i) ?_ (by simpa [r] using lt)
    intro k
    by_cases e : k = i
    · subst k
      simpa [r] using lt.le
    · simp [r,e]
  have he := shift_strict t (avg_mem h.pin) (avg_mem hr.pin) hg
  have hb := hm r q hr
  unfold defect at hb
  exfalso
  linarith only [he,hb]

theorem active_out (h : Feasible C p q) (hm : Peak C t p q) (j : ι) :
    ∃ i, shift (C i j) (p i) = q j := by
  classical
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset ι)
    (fun k => shift (C k j) (p k)) univ_nonempty
  rcases (h.edge i j).eq_or_lt with eq|lt
  · exact ⟨i,eq⟩
  let r k := if k = j then shift (C i j) (p i) else q k
  have hr : Feasible C p r := by
    refine ⟨h.pin,?_,?_⟩
    · intro k
      unfold r
      split
      · exact shift_mem _ (h.pin i)
      · exact h.pout _
    · intro k l
      unfold r
      split
      next e =>
        subst l
        exact hi k (mem_univ k)
      next => exact h.edge _ _
  have hg : avg r < avg q := by
    refine avg_strict (j := j) ?_ (by simpa [r] using lt)
    intro k
    by_cases e : k = j
    · subst k
      simpa [r] using lt.le
    · simp [r,e]
  have hb := hm p r hr
  unfold defect at hb
  exfalso
  linarith only [hg,hb]

theorem peak_open (h : Feasible C p q) (hm : Peak C t p q) (hb : 0 < defect t p q) :
    (∀ i, p i ∈ Set.Ioo (0:ℝ) 1) ∧ (∀ j, q j ∈ Set.Ioo (0:ℝ) 1) := by
  unfold defect at hb
  have h₁ (j : ι) : 0 < q j := by
    by_contra! hle
    have eq : q j = 0 := le_antisymm hle (h.pout j).1
    have hall : p = fun _ => 0 := by
      funext i
      apply le_antisymm _ (h.pin i).1
      simpa only [eq,shift_zero] using (h.reverse i j)
    have he : avg p = 0 := by simp [avg,hall]
    rw [he,shift_zero] at hb
    linarith only [hb,(avg_mem h.pout).1]
  have h₂ (i : ι) : p i < 1 := by
    by_contra! hge
    have eq : p i = 1 := le_antisymm (h.pin i).2 hge
    have hall : q = fun _ => 1 := by
      funext j
      apply le_antisymm (h.pout j).2
      simpa only [eq,shift_one] using (h.edge i j)
    have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have he : avg q = 1 := by simp [avg,hall,hn.ne']
    linarith only [hb,he,(shift_mem t (avg_mem h.pin)).2]
  constructor
  · intro i
    refine ⟨?_,h₂ i⟩
    rcases (h.pin i).1.eq_or_lt with eq|lt
    · obtain ⟨j,hj⟩ := active_in h hm i
      rw [← eq,shift_zero] at hj
      exact (h₁ j).ne hj |>.elim
    · exact lt
  · intro j
    refine ⟨h₁ j,?_⟩
    obtain ⟨i,hi⟩ := active_out h hm j
    rw [← hi]
    simpa only [shift_one] using
      shift_strict (C i j) (h.pin i) (Set.right_mem_Icc.mpr zero_le_one) (h₂ i)

def quality (t : ℝ) (u w : ι → ℝ) := defect t (cdf ∘ u) (cdf ∘ w)

structure Optimal (C : ι → ι → ℝ) (t : ℝ) (u w : ι → ℝ) : Prop where
  bad : 0 < quality t u w
  edge : ∀ i j, u i + C i j ≤ w j
  src : ∀ i, ∃ j, u i + C i j = w j
  dst : ∀ j, ∃ i, u i + C i j = w j
  best : ∀ x y : ι → ℝ, (∀ i j, x i + C i j ≤ y j) → quality t x y ≤ quality t u w

theorem optimal_of_failure (h : Feasible C p q) (hb : 0 < defect t p q) :
    ∃ u w, Optimal C t u w := by
  obtain ⟨r,s,hr,hm,hle⟩ := attain h t
  have he := hb.trans_le hle
  obtain ⟨hin,hout⟩ := peak_open hr hm he
  let u := quantile ∘ r
  let w := quantile ∘ s
  have eu : cdf ∘ u = r := funext fun i => cdf_quantile (hin i)
  have ew : cdf ∘ w = s := funext fun i => cdf_quantile (hout i)
  have hq : quality t u w = defect t r s := by rw [quality,eu,ew]
  have tie (i j : ι) (hc : shift (C i j) (r i) = s j) : u i + C i j = w j := by
    apply cdf_strict.injective
    rw [← shift_cdf, show cdf (u i) = r i from congrFun eu i,
      show cdf (w j) = s j from congrFun ew j, hc]
  refine ⟨u,w,⟨hq.symm ▸ he,?_,?_,?_,?_⟩⟩
  · intro i j
    apply cdf_strict.le_iff_le.mp
    rw [← shift_cdf, show cdf (u i) = r i from congrFun eu i,
      show cdf (w j) = s j from congrFun ew j]
    exact hr.edge i j
  · intro i
    obtain ⟨j,hj⟩ := active_in hr hm i
    exact ⟨j,tie i j hj⟩
  · intro j
    obtain ⟨i,hi⟩ := active_out hr hm j
    exact ⟨i,tie i j hi⟩
  · intro x y hx
    rw [hq]
    apply hm
    refine ⟨fun i => Set.Ioo_subset_Icc_self (cdf_mem (x i)),
      fun j => Set.Ioo_subset_Icc_self (cdf_mem (y j)),?_⟩
    intro i j
    simp only [Function.comp_apply,shift_cdf]
    exact cdf_strict.monotone (hx i j)

#print axioms optimal_of_failure

end Max

section Deriv

open Gauss Filter
open scoped Topology

lemma right_nonpos {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0) : d ≤ 0 := by
  apply le_of_tendsto hf.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,h] with t ht hle
  have ht' : 0 < t := ht
  simpa only [smul_eq_mul, zero_add] using
    mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht').le (sub_nonpos.mpr hle)

lemma second_nonpos {f g : ℝ → ℝ} {d : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g d 0) (hg0 : g 0 = 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0) : d ≤ 0 := by
  by_contra! hpos
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t := by
    filter_upwards [self_mem_nhdsWithin,hg.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)]
      with t ht hgt
    have ht' : 0 < t := ht
    change 0 < t⁻¹ • (g (0+t) - g 0) at hgt
    rw [zero_add,hg0,sub_zero,smul_eq_mul] at hgt
    exact pos_of_mul_pos_right hgt (inv_pos.mpr ht').le
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hh.and h)
  have hu0 : 0 < u := hu
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hu0 hc.continuousOn (fun t _ => hf t)
  have hz' : 0 < g z := (hu' ⟨hz.1,hz.2.le⟩).1
  have hu'': f u ≤ f 0 := (hu' ⟨hu0,le_rfl⟩).2
  rw [he,sub_zero] at hz'
  exact hz'.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu'') hu0.le)

variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {C : ι → ι → ℝ} {t : ℝ} {u w : ι → ℝ}

def moved (u r : ι → ℝ) (z : ℝ) (i : ι) := u i + z * r i
def level (u r : ι → ℝ) (z : ℝ) := avg (cdf ∘ moved u r z)
def speed (u r : ι → ℝ) (z : ℝ) :=
  (∑ i, pdf (moved u r z i) * r i) / Fintype.card ι
def accel (u r : ι → ℝ) :=
  (∑ i, -(u i) * pdf (u i) * (r i)^2) / Fintype.card ι

@[simp] theorem moved_zero (u r : ι → ℝ) : moved u r 0 = u := by
  funext i
  simp only [moved,zero_mul,add_zero]

theorem moved_deriv (u r : ι → ℝ) (z : ℝ) (i : ι) :
    HasDerivAt (fun t => moved u r t i) (r i) z := by
  have h := ((hasDerivAt_id' z).mul_const (r i)).const_add (u i)
  rw [one_mul] at h
  exact h

theorem level_deriv (u r : ι → ℝ) (z : ℝ) : HasDerivAt (level u r) (speed u r z) z := by
  have h : HasDerivAt (fun t => ∑ i, cdf (moved u r t i))
      (∑ i, pdf (moved u r z i) * r i) z :=
    HasDerivAt.fun_sum (A := fun i t => cdf (moved u r t i)) (u := univ)
      (fun i _ => (cdf_deriv _).comp z (moved_deriv u r z i))
  exact h.div_const _

theorem speed_deriv (u r : ι → ℝ) : HasDerivAt (speed u r) (accel u r) 0 := by
  have h : HasDerivAt (fun z => ∑ i, pdf (moved u r z i) * r i)
      (∑ i, -(u i) * pdf (u i) * (r i)^2) 0 := by
    refine HasDerivAt.fun_sum (A := fun i z => pdf (moved u r z i) * r i)
      (A' := fun i => -(u i) * pdf (u i) * (r i)^2) (u := univ) ?_
    intro i _
    have ht := ((pdf_deriv (moved u r 0 i)).comp 0 (moved_deriv u r 0 i)).mul_const (r i)
    rw [moved_zero, mul_assoc _ (r i) (r i), ← pow_two] at ht
    exact ht
  exact h.div_const _

theorem level_prob (u r : ι → ℝ) (z : ℝ) :
    level u r z ∈ Set.Ioo (0:ℝ) 1 := by
  simpa only [level,avg,Function.comp_apply,mix,zero_add,card_univ] using
    mix_prob (S := univ) univ_nonempty (moved u r z) 0

def multiplier (t x : ℝ) := Real.exp (-t * quantile x - t^2/2)
def along (t : ℝ) (u w r s : ι → ℝ) (z : ℝ) :=
  quality t (moved u r z) (moved w s z)
def changeRate (t : ℝ) (u w r s : ι → ℝ) (z : ℝ) :=
  multiplier t (level u r z) * speed u r z - speed w s z

theorem along_deriv (t : ℝ) (u w r s : ι → ℝ) (z : ℝ) :
    HasDerivAt (along t u w r s) (changeRate t u w r s z) z :=
  ((shift_deriv t (level_prob u r z)).comp z (level_deriv u r z)).sub (level_deriv w s z)

theorem rate_deriv (t : ℝ) (u w r s : ι → ℝ) (h : speed u r 0 = 0) :
    HasDerivAt (changeRate t u w r s)
      (multiplier t (avg (cdf ∘ u)) * accel u r - accel w s) 0 := by
  have hq := (quantile_deriv (level_prob u r 0)).comp 0 (level_deriv u r 0)
  have hm := (((hq.const_mul (-t)).sub_const (t^2/2)).exp.mul (speed_deriv u r)).sub
    (speed_deriv w s)
  simp only [h,mul_zero,zero_add] at hm
  have hz : level u r 0 = avg (cdf ∘ u) := by rw [level,moved_zero]
  rw [← hz]
  exact hm

def Direction (C : ι → ι → ℝ) (u w r s : ι → ℝ) : Prop :=
  ∀ i j, u i + C i j = w j → r i ≤ s j

theorem Optimal.down (ho : Optimal C t u w) {r s : ι → ℝ}
    (hd : Direction C u w r s) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), along t u w r s z ≤ along t u w r s 0 := by
  have he (i j : ι) : ∀ᶠ z in 𝓝[>] (0:ℝ),
      moved u r z i + C i j ≤ moved w s z j := by
    rcases (ho.edge i j).eq_or_lt with eq|lt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hp : 0 < z := hz
      unfold moved
      linarith only [eq,mul_le_mul_of_nonneg_left (hd i j eq) hp.le]
    · have h0 : moved u r 0 i + C i j < moved w s 0 j := by simpa only [moved_zero] using lt
      have ha := (moved_deriv u r 0 i).continuousAt.add_const (C i j)
      have hb := (moved_deriv w s 0 j).continuousAt
      exact ((ha.eventually_lt hb h0).mono fun _ hh => hh.le).filter_mono nhdsWithin_le_nhds
  have hf : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ i j, moved u r z i + C i j ≤ moved w s z j :=
    eventually_all.mpr fun i => eventually_all.mpr (he i)
  filter_upwards [hf] with z hz
  rw [along,along,moved_zero,moved_zero]
  exact ho.best _ _ hz

def P (t : ℝ) (u : ι → ℝ) (i : ι) := multiplier t (avg (cdf ∘ u)) * pdf (u i)
def Q (w : ι → ℝ) (j : ι) := pdf (w j)

theorem P_pos (t : ℝ) (u : ι → ℝ) (i : ι) : 0 < P t u i :=
  mul_pos (exp_pos _) (pdf_pos _)

theorem Q_pos (w : ι → ℝ) (j : ι) : 0 < Q w j := pdf_pos _

theorem Optimal.first_variation (ho : Optimal C t u w) {r s : ι → ℝ}
    (hd : Direction C u w r s) :
    (∑ i, P t u i * r i) ≤ ∑ j, Q w j * s j := by
  have h := right_nonpos (along_deriv t u w r s 0) (ho.down hd)
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [changeRate,level,speed,speed,moved_zero,moved_zero,
    sub_nonpos,← mul_div_assoc,div_le_div_iff_of_pos_right hn,mul_sum] at h
  simpa only [P,Q,mul_assoc] using h

theorem Optimal.second_variation (ho : Optimal C t u w) {r s : ι → ℝ}
    (hd : Direction C u w r s) (hr : ∑ i, P t u i * r i = 0)
    (hs : ∑ j, Q w j * s j = 0) :
    (∑ j, w j * Q w j * (s j)^2) ≤ ∑ i, u i * P t u i * (r i)^2 := by
  have h₁ : speed u r 0 = 0 := by
    unfold speed
    rw [moved_zero]
    have h0 : multiplier t (avg (cdf ∘ u)) * (∑ i, pdf (u i) * r i) = 0 := by
      rw [mul_sum]
      simpa only [P,mul_assoc] using hr
    rw [(mul_eq_zero.mp h0).resolve_left (exp_pos _).ne', zero_div]
  have h₂ : speed w s 0 = 0 := by
    rw [speed,moved_zero,show ∑ j, pdf (w j)*s j = 0 from hs,zero_div]
  have h0 : changeRate t u w r s 0 = 0 := by rw [changeRate,h₁,h₂,mul_zero,sub_zero]
  have h := second_nonpos (along_deriv t u w r s)
    (rate_deriv t u w r s h₁) h0 (ho.down hd)
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [accel,accel,sub_nonpos,← mul_div_assoc,div_le_div_iff_of_pos_right hn,mul_sum] at h
  apply neg_le_neg_iff.mp
  rw [← sum_neg_distrib, ← sum_neg_distrib]
  convert h using 1
  · exact sum_congr rfl fun _ _ => by unfold P; ring
  · exact sum_congr rfl fun _ _ => by unfold Q; ring

#print axioms Optimal.first_variation
#print axioms Optimal.second_variation

end Deriv

section Balance

open Gauss Filter
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {C : ι → ι → ℝ} {t : ℝ} {u w : ι → ℝ}

def Invariant (C : ι → ι → ℝ) (u w r s : ι → ℝ) : Prop :=
  ∀ i j, u i + C i j = w j → r i = s j

theorem Optimal.balance (ho : Optimal C t u w) {r s : ι → ℝ}
    (h : Invariant C u w r s) :
    (∑ i, P t u i * r i) = ∑ j, Q w j * s j := by
  apply le_antisymm (ho.first_variation (fun i j he => (h i j he).le))
  have h' : Direction C u w (fun i => -r i) (fun j => -s j) :=
    fun i j he => (congrArg Neg.neg (h i j he)).le
  simpa only [mul_neg,sum_neg_distrib,neg_le_neg_iff] using ho.first_variation h'

theorem Optimal.constant (ho : Optimal C t u w) {r s : ι → ℝ}
    (sep : ∀ i j, u i < w j) (h : Invariant C u w r s) :
    ∃ z, (∀ i, r i = z) ∧ (∀ i, s i = z) := by
  classical
  let z := (∑ i, P t u i * r i) / ∑ i, P t u i
  let p i := r i - z
  let q j := s j - z
  have h0 : Invariant C u w p q := fun i j e => by
    change r i - z = s j - z
    rw [h i j e]
  have hp : 0 < ∑ i, P t u i := sum_pos (fun i _ => P_pos t u i) univ_nonempty
  have hp0 : ∑ i, P t u i * p i = 0 := by
    simp only [p,mul_sub,sum_sub_distrib,← sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hp.ne').symm
  have hq0 := (ho.balance h0).symm.trans hp0
  have h₁ := ho.second_variation (r := p) (s := q) (fun i j e => (h0 i j e).le) hp0 hq0
  have h₂ : ∑ i, P t u i * (p i)^2 = ∑ j, Q w j * (q j)^2 :=
    ho.balance (r := fun i => (p i)^2) (s := fun j => (q j)^2)
      (fun i j e => congrArg (fun x : ℝ => x^2) (h0 i j e))
  obtain ⟨m,_,hm⟩ := exists_max_image (univ : Finset ι) u univ_nonempty
  have h₃ : ∑ i, u i * P t u i * (p i)^2 ≤ u m * ∑ i, P t u i * (p i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm i hi) (mul_nonneg (P_pos _ _ _).le (sq_nonneg _))
  rw [h₂,mul_sum] at h₃
  have he : ∀ j, q j = 0 := by
    intro j
    by_contra hq
    apply (h₁.trans h₃).not_gt
    refine sum_lt_sum (fun i _ => ?_) ⟨j,mem_univ _,?_⟩
    · rw [mul_assoc (w i)]
      exact mul_le_mul_of_nonneg_right (sep m i).le (mul_nonneg (Q_pos _ _).le (sq_nonneg _))
    · rw [mul_assoc (w j)]
      exact mul_lt_mul_of_pos_right (sep m j) (mul_pos (Q_pos _ _) (sq_pos_of_ne_zero hq))
  refine ⟨z,?_,fun j => sub_eq_zero.mp (he j)⟩
  intro i
  obtain ⟨j,hj⟩ := ho.src i
  exact (h i j hj).trans (sub_eq_zero.mp (he j))

theorem Optimal.hall (ho : Optimal C t u w) (A B : Finset ι)
    (h : ∀ i ∈ A, ∀ j, u i + C i j = w j → j ∈ B) :
    (∑ i ∈ A, P t u i) ≤ ∑ j ∈ B, Q w j := by
  classical
  let r (i : ι) : ℝ := if i ∈ A then 1 else 0
  let s (j : ι) : ℝ := if j ∈ B then 1 else 0
  have hd : Direction C u w r s := by
    intro i j e
    by_cases hi : i ∈ A
    · simp [r,s,hi,h i hi j e]
    · by_cases hj : j ∈ B <;> simp [r,s,hi,hj]
  simpa only [r,s,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    using ho.first_variation hd

theorem Optimal.hall' (ho : Optimal C t u w) (A B : Finset ι)
    (h : ∀ j ∈ B, ∀ i, u i + C i j = w j → i ∈ A) :
    (∑ j ∈ B, Q w j) ≤ ∑ i ∈ A, P t u i := by
  classical
  let r (i : ι) : ℝ := if i ∈ A then -1 else 0
  let s (j : ι) : ℝ := if j ∈ B then -1 else 0
  have hd : Direction C u w r s := by
    intro i j e
    by_cases hj : j ∈ B
    · simp [r,s,hj,h j hj i e]
    · by_cases hi : i ∈ A <;> simp [r,s,hi,hj]
  simpa only [r,s,mul_ite,mul_neg,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_neg_distrib,neg_le_neg_iff] using ho.first_variation hd

#print axioms Optimal.hall
#print axioms Optimal.constant

end Balance

section Grid

open Gauss
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Input and output weights at a common translated integer grid. -/
structure Line where
  x : ℝ
  coeff : ℝ
  pos : 0 < coeff

def Line.p (L : Line) (a : ℝ) (i : ℕ) := L.coeff * pdf (L.x + i*a)
def Line.q (L : Line) (a d : ℝ) (i : ℕ) := pdf (L.x + i*a + d)

theorem Line.p_pos (L : Line) (a : ℝ) (i : ℕ) : 0 < L.p a i := mul_pos L.pos (pdf_pos _)
theorem Line.q_pos (L : Line) (a d : ℝ) (i : ℕ) : 0 < L.q a d i := pdf_pos _

structure Grid (c : ι → ι → ℕ) (a d : ℝ) (L : Line) (U V : ι → ℕ) : Prop where
  root : ∃ i, U i = 0
  edge : ∀ i j, U i ≤ V j + c i j
  src : ∀ i, ∃ j, U i = V j + c i j
  dst : ∀ j, ∃ i, U i = V j + c i j
  hall : ∀ A B : Finset ι, (∀ i ∈ A, ∀ j, U i = V j + c i j → j ∈ B) →
    (∑ i ∈ A, L.p a (U i)) ≤ ∑ j ∈ B, L.q a d (V j)
  back : ∀ A B : Finset ι, (∀ j ∈ B, ∀ i, U i = V j + c i j → i ∈ A) →
    (∑ j ∈ B, L.q a d (V j)) ≤ ∑ i ∈ A, L.p a (U i)

def price (c : ι → ι → ℕ) (a d : ℝ) (i j : ι) := d - c i j * a

variable {c : ι → ι → ℕ} {a d t : ℝ} {u w : ι → ℝ}

theorem Optimal.grid_witness (ho : Optimal (price c a d) t u w)
    (ha : 0 < a) (hc : ∀ i, c i i = 0) (sep : ∀ i j, u i < w j) :
    ∃ (x : ℝ) (U V : ι → ℕ), (∃ i, U i = 0) ∧
     (∀ i, u i = x + U i*a) ∧ (∀ j, w j = x + V j*a + d) := by
  classical
  obtain ⟨m,_,hm⟩ := exists_min_image (univ : Finset ι) u univ_nonempty
  let x := u m
  let r (i : ι) : ℝ := if ∃ n : ℕ, u i = x + n*a then 1 else 0
  let s (j : ι) : ℝ := if ∃ n : ℕ, w j = x + n*a + d then 1 else 0
  have hv (j : ι) : x+d ≤ w j := by
    have h := ho.edge j j
    rw [price,hc,Nat.cast_zero,zero_mul,sub_zero] at h
    exact (add_le_add_left (hm j (mem_univ _)) d).trans h
  have he : Invariant (price c a d) u w r s := by
    intro i j h
    unfold price at h
    have iff' : (∃ n : ℕ, u i = x + n*a) ↔ (∃ n : ℕ, w j = x + n*a + d) := by
      constructor
      · rintro ⟨n,hn⟩
        have hc' : (c i j : ℝ) ≤ n := by
          apply le_of_mul_le_mul_right _ ha
          linarith only [h, hn, hv j]
        have hcn : c i j ≤ n := by exact_mod_cast hc'
        refine ⟨n-c i j,?_⟩
        rw [Nat.cast_sub hcn]
        linarith only [h,hn]
      · rintro ⟨n,hn⟩
        refine ⟨n+c i j,?_⟩
        rw [Nat.cast_add]
        linarith only [h,hn]
    simp only [r,s,iff']
  obtain ⟨z,hz,hz'⟩ := ho.constant sep he
  have hr : r m = 1 := ite_eq_left ⟨0,by simp [x]⟩
  have heq : z = 1 := (hz m).symm.trans hr
  have hin (i : ι) : ∃ n : ℕ, u i = x + n*a := by
    by_contra hf
    have hh := (hz i).trans heq
    rw [show r i = 0 from ite_eq_right hf] at hh
    exact zero_ne_one hh
  have hout (j : ι) : ∃ n : ℕ, w j = x + n*a+d := by
    by_contra hf
    have hh := (hz' j).trans heq
    rw [show s j = 0 from ite_eq_right hf] at hh
    exact zero_ne_one hh
  choose U hU using hin
  choose V hV using hout
  refine ⟨x,U,V,⟨m,?_⟩,hU,hV⟩
  have h0 : (U m : ℝ)*a = 0 := by
    have hh := hU m
    unfold x at hh
    linarith only [hh]
  exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right ha.ne')

theorem Optimal.grid (ho : Optimal (price c a d) t u w)
    (ha : 0 < a) (hc : ∀ i, c i i = 0) (sep : ∀ i j, u i < w j) :
    ∃ (L : Line) (U V : ι → ℕ), Grid c a d L U V ∧
     (∀ i, u i = L.x + U i*a) ∧ (∀ j, w j = L.x + V j*a + d) := by
  obtain ⟨x,U,V,hm,hU,hV⟩ := ho.grid_witness ha hc sep
  let L : Line := ⟨x,multiplier t (avg (cdf ∘ u)),exp_pos _⟩
  have he (i j : ι) : U i = V j + c i j ↔ u i + price c a d i j = w j := by
    rw [hU,hV,price]
    constructor
    · intro hij
      rw [hij,Nat.cast_add]
      ring
    · intro hij
      have hn : (U i:ℝ) = (V j:ℝ) + c i j := by
        apply mul_right_cancel₀ ha.ne'
        linarith only [hij]
      exact_mod_cast hn
  have hp (i : ι) : L.p a (U i) = P t u i := by
    rw [P,hU]
    rfl
  have hq (j : ι) : L.q a d (V j) = Q w j := by
    rw [Q,hV]
    rfl
  refine ⟨L,U,V,⟨hm,?_,?_,?_,?_,?_⟩,hU,hV⟩
  · intro i j
    have h := ho.edge i j
    rw [hU,hV,price] at h
    have hn : (U i:ℝ) ≤ (V j:ℝ) + c i j := by
      apply le_of_mul_le_mul_right _ ha
      linarith only [h]
    exact_mod_cast hn
  · intro i
    obtain ⟨j,hj⟩ := ho.src i
    exact ⟨j,(he _ _).mpr hj⟩
  · intro j
    obtain ⟨i,hi⟩ := ho.dst j
    exact ⟨i,(he _ _).mpr hi⟩
  · intro A B h
    simp only [hp,hq]
    exact ho.hall A B (fun i hi j e => h i hi j ((he i j).mpr e))
  · intro A B h
    simp only [hp,hq]
    exact ho.hall' A B (fun j hj i e => h j hj i ((he i j).mpr e))

#print axioms Optimal.grid

end Grid

end CollatzLocal.Narrow.DensityRoute.Port.Clip
end
end
