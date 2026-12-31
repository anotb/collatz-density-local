module
public import D37DeltaOctSum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Gaussian comparison for all eight low labels, including empty fibers. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
open Gauss Finset

set_option maxHeartbeats 1500000

theorem pad {p q : ℕ → ℝ} {a d : ℝ} (ha : 0 < a)
    (hp : ∀ i < 8, p i < 1) (hp' : ∃ i < 8, 0 < p i)
    (hpq : ∀ i < 8, ∀ j < 8, shift (d-(cost (delta i j) : ℝ)*a) (p i) ≤ q j) :
    ∃ u v : ℕ → ℝ, (∀ i < 8, p i ≤ cdf (u i)) ∧
      (∀ j < 8, cdf (v j+d) ≤ q j) ∧
      (∀ i < 8, ∀ j < 8, u i - v j ≤ (cost (delta i j) : ℝ)*a) := by
  obtain ⟨l,hl,hp₀⟩ := hp'
  let u (i : ℕ) := if 0 < p i then quantile (p i) else quantile (p l)-3*a
  have aux (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) :
      cdf (u i - (cost (delta i j) : ℝ)*a + d) ≤ q j := by
    by_cases e : 0 < p i
    · have hh := hpq i hi j hj
      rw [shift_eq _ ⟨e,hp i hi⟩] at hh
      refine le_trans (cdf_strict.monotone ?_) hh
      simp only [u,ite_eq_left e]
      linarith
    have hh := hpq l hl j hj
    rw [shift_eq _ ⟨hp₀,hp l hl⟩] at hh
    refine le_trans (cdf_strict.monotone ?_) hh
    simp only [u,ite_eq_right e]
    have hc : (cost (delta l j) : ℝ) ≤ 3 := by
      have ht : cost (delta l j) ≤ 3 := by
        unfold cost
        split <;> first | exact le_rfl | exact (small_le _).trans (by decide)
      exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_right hc ha.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (cost (delta i j))) ha.le]
  have hh (j : ℕ) : ∃ k ∈ range 8, ∀ i ∈ range 8,
      u i - (cost (delta i j) : ℝ)*a ≤ u k - (cost (delta k j) : ℝ)*a :=
    exists_max_image (range 8) (fun i => u i - (cost (delta i j) : ℝ)*a)
      ⟨0, by simp⟩
  choose k hk hm using hh
  let v (j : ℕ) := u (k j) - (cost (delta (k j) j) : ℝ)*a
  refine ⟨u,v,?_,fun j hj => aux (k j) (mem_range.mp (hk j)) j hj,?_⟩
  · intro i hi
    by_cases e : 0 < p i
    · simpa only [u,ite_eq_left e] using (cdf_quantile ⟨e,hp i hi⟩).ge
    exact (le_of_not_gt e).trans (cdf_pos _).le
  intro i hi j _
  unfold v
  linarith only [hm j i (mem_range.mpr hi)]

theorem compare {v : ℝ} (hv : Var v) : Compare v := by
  intro a d s ha hsq hd hda hs hvs p q hp hq hpq
  have hr : (range 8).Nonempty := ⟨0,by simp⟩
  have h8 : ((range 8).card : ℝ) = 8 := by norm_num
  have hu : (∑ i ∈ range 8, p i) / 8 ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sum_nonneg fun i hi => (hp i (mem_range.mp hi)).1)
      (by norm_num), (div_le_one (by norm_num : (0:ℝ)<8)).mpr ?_⟩
    simpa using sum_le_sum (s := range 8) (f := p) (g := fun _ => (1 : ℝ))
      (fun i hi => (hp i (mem_range.mp hi)).2)
  by_cases hfull : ∃ i < 8, p i = 1
  · obtain ⟨i,hi,hpi⟩ := hfull
    apply (shift_mem (s*d) hu).2.trans
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<8),one_mul]
    have hq' (j : ℕ) (hj : j ∈ range 8) : 1 ≤ q j := by
      simpa [hpi] using hpq i hi j (mem_range.mp hj)
    simpa using sum_le_sum hq'
  have hp' (i : ℕ) (hi : i < 8) : p i < 1 :=
    lt_of_le_of_ne (hp _ hi).2 (fun he => hfull ⟨i,hi,he⟩)
  by_cases hpos : ∃ i < 8, 0 < p i
  · obtain ⟨u,r,hu',hr',he⟩ := pad ha hp' hpos hpq
    obtain ⟨w,hw,hl,hg⟩ := close ha hd hda he
    have hvar := hv ha hsq hs hvs w hw
    calc
      _ ≤ shift (s*d) (mix (range 8) w 0) := by
        apply shift_mono _ hu (Set.Ioo_subset_Icc_self (mix_prob hr w 0))
        simp only [mix,zero_add,h8]
        exact div_le_div_of_nonneg_right ((sum_le_sum fun i hi => hu' i (mem_range.mp hi)).trans hl)
          (by norm_num)
      _ ≤ mix (range 8) w d := by simpa only [sub_zero] using hvar.comparison hr hs hd
      _ ≤ _ := by
        simp only [mix,h8,add_comm d]
        exact div_le_div_of_nonneg_right (hg.trans (sum_le_sum fun i hi => hr' i (mem_range.mp hi)))
          (by norm_num)
  have he : ∑ i ∈ range 8, p i = 0 := sum_eq_zero fun i hi =>
    le_antisymm (le_of_not_gt (fun ht => hpos ⟨i,mem_range.mp hi,ht⟩)) (hp i (mem_range.mp hi)).1
  rw [he, zero_div, shift_zero]
  exact div_nonneg (sum_nonneg fun i hi => hq i (mem_range.mp hi)) (by norm_num)

#print axioms compare
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
