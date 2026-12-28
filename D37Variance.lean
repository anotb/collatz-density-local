module

public import D37VarianceCenter
public import Level.Five.GateNarrowProfileWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Gaussian variance of four locations constrained by two cheap
changes and a single directed expensive change per row and column. -/

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variance
open Gauss Real Finset
set_option maxHeartbeats 1600000

private theorem log_density (x t y : ℝ) :
    log (pdf (x+t*y)) = -(t*y)*x - (t*y)^2/2 + log (pdf x) := by
  rw [pdf_shift,Real.log_mul (exp_pos _).ne' (pdf_pos _).ne',Real.log_exp]

private theorem density_ratio {x t d y : ℝ} (hd : 0 ≤ d)
    (h₀ : pdf (x+t*span d) ≤ pdf x) (h₁ : d ≤ y) (h₂ : y ≤ inside d) :
    pdf (x+t*span d)*(pdf x/pdf (x+t*span d))^(d/span d) ≤ pdf (x+t*y) := by
  have hr := span_pos hd
  have hl := Real.log_le_log (pdf_pos _) h₀
  rw [log_density] at hl
  have h₃ : 0 ≤ t*x+t^2*span d/2 := by
    apply nonneg_of_mul_nonneg_right _ hr
    linarith only [hl]
  have h₄ : d ≤ span d-y := by unfold span inside at *; linarith only [h₂]
  have h₅ := mul_le_mul_of_nonneg_right h₄ h₃
  have h₆ := mul_nonneg (mul_nonneg (sq_nonneg t) (hd.trans h₁)) (hd.trans h₄)
  have h₇ : d / span d * (span d * (t*x+t^2*span d/2)) =
      d * (t*x+t^2*span d/2) := by rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']
  have h₈ : log (pdf x) - log (pdf (x+t*span d)) =
      span d * (t*x+t^2*span d/2) := by rw [log_density]; ring
  have hp := pdf_pos (x+t*span d)
  have hx := pdf_pos x
  rw [Real.rpow_def_of_pos (div_pos hx hp)]
  apply (Real.log_le_log_iff (mul_pos hp (exp_pos _)) (pdf_pos _)).mp
  rw [Real.log_mul hp.ne' (exp_pos _).ne',Real.log_exp,Real.log_div hx.ne' hp.ne',
    h₈, mul_comm _ (d/span d), h₇,log_density,log_density]
  linarith only [h₅,h₆]

private theorem middle {x t d k y : ℝ}
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hk' : k ≤ 0.33)
    (h₀ : pdf (x+t*span d) ≤ pdf x) (h₁ : d ≤ y) (h₂ : y ≤ inside d) :
    ((y-center k d)^2 - 0.707^2) * pdf (x+t*y) ≤
      ((inside d-center k d)^2 - 0.707^2) *
        (pdf (x+t*span d)*(pdf x/pdf (x+t*span d))^(d/span d)) := by
  have ha : 0 ≤ inside d-y := sub_nonneg.mpr h₂
  have hb : 0 ≤ inside d+y-2*center k d := by
    unfold inside center
    linarith only [h₁, mul_le_mul_of_nonneg_right hk' hd]
  have hc : 0 ≤ inside d-center k d := by linarith only [ha,hb]
  have hd' : inside d-center k d ≤ 0.707 := by
    unfold inside center
    linarith only [hd,mul_nonneg hk hd]
  have hs : (y-center k d)^2 ≤ (inside d-center k d)^2 := by
    linarith only [mul_nonneg ha hb]
  have ht := sub_nonpos.mpr (pow_le_pow_left₀ hc hd' 2)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub hs le_rfl) (pdf_pos _).le).trans
    (mul_le_mul_of_nonpos_left (density_ratio hd h₀ h₁ h₂) ht)

variable {ι : Type*} {S : Finset ι} {z : ι → ℝ} {s t x : ℝ}

private theorem centered (hs : S.Nonempty) (hv : s^2 ≤ 1 - t^2/2) (c : ℝ)
    (hc : (∑ i ∈ S, ((z i - c)^2 - 0.707^2*t^2) * pdf (x + z i)) ≤ 0) :
    second S z x * mass S z x - first S z x ^ 2 ≤ (1 - s ^ 2) * mass S z x ^ 2 := by
  have h₁ : second S z x - 2*c*first S z x + (c^2 - 0.707^2*t^2)*mass S z x ≤ 0 := by
    refine le_trans (le_of_eq ?_) hc
    unfold second first mass
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have h₂ : 0.707^2*t^2 ≤ 1-s^2 := by linarith only [hv,sq_nonneg t]
  linarith only [mul_nonpos_of_nonpos_of_nonneg h₁ (mass_pos hs z x).le,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (mass S z x)),
    sq_nonneg (first S z x - c * mass S z x)]

private theorem oriented {d : ℝ} {i j : ι}
    (hs : S.card = 4) (hv : s^2 ≤ 1-t^2/2) (hd : 0 ≤ d) (hD : d ≤ 0.661)
    (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i) (hj' : z j = z i + t*span d)
    (h₀ : pdf (x+z j) ≤ pdf (x+z i))
    (hz : ∀ l ∈ S, l ≠ i → l ≠ j → ∃ y : ℝ, d ≤ y ∧ y ≤ inside d ∧ z l = z i + t*y) :
    second S z x * mass S z x - first S z x ^ 2 ≤ (1 - s ^ 2) * mass S z x ^ 2 := by
  classical
  let u := pdf (x+z i)/pdf (x+z j)
  have hu : 1 ≤ u := (one_le_div (pdf_pos _)).mpr h₀
  obtain ⟨k,hk,hk',hh⟩ := center_exists hd hD hu
  let c := z i+t*center k d
  let f (l : ι) := ((z l-c)^2-0.707^2*t^2)*pdf (x+z l)
  let P := t^2*pdf (x+z j)
  let B := ((inside d-center k d)^2-0.707^2)*(u^(d/span d))
  have hf : f i = P*(u*((center k d)^2-0.707^2)) := by
    have hp := pdf_pos (x+z j)
    unfold f P u c
    field_simp
    ring
  have hg : f j = P*((span d-center k d)^2-0.707^2) := by
    unfold f P c
    rw [hj']
    ring
  have hj₁ : j ∈ S.erase i := mem_erase.mpr ⟨hne,hj⟩
  have hc : ((S.erase i).erase j).card = 2 := by
    rw [card_erase_of_mem hj₁,card_erase_of_mem hi,hs]
  have hf' : (∑ l ∈ (S.erase i).erase j, f l) ≤ 2*(P*B) := by
    calc
      _ ≤ ∑ _l ∈ (S.erase i).erase j, P*B := by
        apply sum_le_sum
        intro l hl
        obtain ⟨hlj,hl'⟩ := mem_erase.mp hl
        obtain ⟨hli,hl''⟩ := mem_erase.mp hl'
        obtain ⟨y,hy,hy',hy''⟩ := hz l hl'' hli hlj
        have hw : pdf (x + z i + t*span d) ≤ pdf (x + z i) := by
          rwa [add_assoc,← hj']
        have hb := mul_le_mul_of_nonneg_left (middle hd hk hk' hw hy hy') (sq_nonneg t)
        unfold f c P B u
        rw [hy'',hj',← add_assoc x _ (t*y),← add_assoc x _ (t*span d)]
        linarith only [hb]
      _ = _ := by rw [sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat]
  apply centered (t:=t) ⟨i,hi⟩ hv c
  change (∑ l ∈ S, f l) ≤ 0
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hj₁,hf,hg]
  have hp : 0 ≤ P := mul_nonneg (sq_nonneg t) (pdf_pos _).le
  unfold B at hf'
  unfold test at hh
  linarith only [hf',mul_nonpos_of_nonneg_of_nonpos hp hh]

theorem four {ι : Type*} {S : Finset ι} {z : ι → ℝ} {a b t s : ℝ}
    (hs : S.card = 4) (ht : 0 < t) (hv : s^2 ≤ 1 - t^2/2)
    (hab : a ≤ b) (hb : b ≤ 1850/1000) (ha : 33*a + 17*b ≤ 707/10)
    (hcost : ∀ i ∈ S, ∀ j ∈ S, z i - z j ≤ b*t)
    (hmid : ∀ i ∈ S, ∀ j ∈ S, a*t < z i - z j →
      ∀ k ∈ S, k ≠ i → k ≠ j → z i - z k ≤ a*t ∧ z k - z j ≤ a*t) :
    Gauss.VarianceBound S z s := by
  classical
  have h₀ : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,hmin⟩ := exists_min_image S z h₀
  obtain ⟨j,hj,hmax⟩ := exists_max_image S z h₀
  rcases le_or_gt (z j-z i) (1.414*t) with h | h
  · refine variance_interval (a:=z i) (b:=z j) h₀ (fun l hl => ⟨hmin l hl,hmax l hl⟩) ?_
    have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr (hmin j hj)) h 2
    linarith only [h₁,hv,sq_nonneg t]
  have hne : j ≠ i := by
    intro he
    rw [he,sub_self] at h
    exact h.not_ge (by positivity)
  let d := ((z j-z i)/t-1.414)/0.66
  have hr : span d = (z j-z i)/t := by unfold span d; ring
  have he : span d*t = z j-z i := by rw [hr,div_mul_cancel₀ _ ht.ne']
  have hl : 1.414 < span d := by rw [hr]; exact (lt_div_iff₀ ht).mpr h
  have hu : span d ≤ b := by rw [hr]; exact (div_le_iff₀ ht).mpr (hcost j hj i hi)
  have hd : 0 ≤ d := by unfold span at hl; linarith only [hl]
  have hD : d ≤ 0.661 := by unfold span at hu; linarith only [hu,hb]
  have ha' : a ≤ inside d := by unfold inside; unfold span at hu; linarith only [hu,ha]
  have ha'' : a*t < z j-z i := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith only [ha,hab]) ht.le) h
  have hcost' (l : ι) (hl' : l ∈ S) (hli : l ≠ i) (hlj : l ≠ j) :
      z j - z l ≤ inside d*t ∧ z l - z i ≤ inside d*t := by
    have hh := hmid j hj i hi ha'' l hl' hlj hli
    have h' := mul_le_mul_of_nonneg_right ha' ht.le
    exact ⟨hh.1.trans h',hh.2.trans h'⟩
  have hh : inside d*t + d*t = z j-z i := by
    rw [← he]
    unfold inside span
    ring
  intro x
  rcases le_total (pdf (x+z j)) (pdf (x+z i)) with hw | hw
  · refine oriented hs hv hd hD hi hj hne (by linarith only [he]) hw ?_
    intro l hl' hli hlj
    have hx := hcost' l hl' hli hlj
    exact ⟨(z l-z i)/t,(le_div_iff₀ ht).mpr (by linarith only [hx.1,hh]),
      (div_le_iff₀ ht).mpr hx.2,by rw [mul_div_cancel₀ _ ht.ne']; ring⟩
  refine oriented (t:=-t) hs (by simpa using hv) hd hD hj hi hne.symm
    (by linarith only [he]) hw ?_
  intro l hl' hlj hli
  have hx := hcost' l hl' hli hlj
  exact ⟨(z j-z l)/t,(le_div_iff₀ ht).mpr (by linarith only [hx.2,hh]),
    (div_le_iff₀ ht).mpr hx.1,by rw [neg_mul, mul_div_cancel₀ _ ht.ne']; ring⟩

#print axioms four

end CollatzLocal.Narrow.DensityRoute.Port.Variance
end
end
