module

public import Level.Credit.Expand
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A large layer below the cutoff

Expand before applying the cutoff. Each discarded child is light,
and there are at most six children per parent. During the first
⌊.51n⌋ steps this limits losses even without a hypothesis on layer size.
The mass acquired in those steps improves the final exponent.
-/

@[expose] public section
namespace FourRoute.Ten.Credit
open Finset
open FourRoute.Ten.Tree (layer mem_layer edges output output_inj Legal odd_child relation tip)

private theorem width (u : ℕ) :
    ((range 16).filter (fun i => Legal u (i+1))).card ≤ 6 := by
  have ht : ∀ r : Fin 9, ((range 16).filter (fun i => Legal r.val (i+1))).card ≤ 6 := by
    decide +kernel
  have hm (a : ℕ) : Legal u a ↔ Legal (u % 9) a := by
    have he : 2 ^ a * (u % 9) % 9 = 2 ^ a * u % 9 := by
      rw [Nat.mul_mod (2^a) (u % 9), Nat.mod_mod, ← Nat.mul_mod]
    unfold Legal Tree.child
    omega
  have hh : (range 16).filter (fun i => Legal u (i+1)) =
      (range 16).filter (fun i => Legal (u%9) (i+1)) :=
    filter_congr fun _ _ => hm _
  rw [hh]
  exact ht ⟨u % 9, by omega⟩

private theorem count_edges (A : Finset ℕ) : (edges A).card ≤ 6 * A.card := by
  calc
    _ = ∑ _p ∈ edges A, (1 : ℕ) := by simp
    _ = ∑ u ∈ A, ((range 16).filter (fun i => Legal u (i+1))).card := by
      rw [edges, sum_filter, sum_product]
      refine sum_congr rfl fun u _ => ?_
      change (∑ i ∈ range 16, if Legal u (i+1) then 1 else 0) = _
      rw [← sum_filter]
      simp
    _ ≤ ∑ _u ∈ A, 6 := sum_le_sum fun u _ => width u
    _ = _ := by simp [mul_comm]

private theorem beyond {X u : ℕ} (hx : 0 < X) (h : X ≤ u) :
    wt u * root X ^ 5 ≤ 2 ^ 37 := by
  have hu := root_pos (hx.trans_le h)
  have hh : root X ^ 5 ≤ root u ^ 5 := by
    apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
    rw [root_fifth, root_fifth]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) _
  have hv : (val u : ℝ) ≤ 2 ^ 37 := by exact_mod_cast (val_lt u).le
  rw [wt, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul hv hh (pow_nonneg (root_nonneg _) _) (by positivity)

private theorem boundary {X : ℕ} {A O : Finset ℕ} {m : ℝ}
    (hx : 0 < X) (ho : O.card ≤ 6 * A.card) (h : 2 ^ 23 * (A.card : ℝ) ≤ root X ^ 5 * m) :
    ∑ u ∈ O.filter (fun u => ¬u < X), wt u ≤ 98304 * m := by
  apply le_of_mul_le_mul_right _ (pow_pos (root_pos hx) 5)
  rw [sum_mul]
  let B := O.filter fun u => ¬u < X
  calc
    _ ≤ ∑ _u ∈ B, (2 : ℝ) ^ 37 := by
      exact sum_le_sum fun u hu => beyond hx (le_of_not_gt (mem_filter.mp hu).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hc : (B.card : ℝ) ≤ 6 * A.card := by
        exact_mod_cast (card_le_card (filter_subset _ _)).trans ho
      linarith only [hc,h]

private theorem take_step {X j : ℕ} {A : Finset ℕ} {m : ℝ}
    (hx : 0 < X) (ha : A ⊆ layer X j) (h : 2 ^ 23 * (A.card : ℝ) ≤ root X ^ 5 * m) :
    ∃ B ⊆ layer X (j+1), B.card ≤ 6 * A.card ∧
      1.0059 * ∑ u ∈ A, wt u ≤ (∑ u ∈ B, wt u) + 98304 * m := by
  let O := (edges A).image output
  have ho : ∀ u ∈ A, Odd u := fun _ hu => (mem_layer.mp (ha hu)).2.1
  have hc : O.card ≤ 6 * A.card := card_image_le.trans (count_edges A)
  refine ⟨O.filter (fun u => u < X), ?_, (card_le_card (filter_subset _ _)).trans hc, ?_⟩
  · intro x hx
    obtain ⟨hm, hlt⟩ := mem_filter.mp hx
    obtain ⟨⟨u,i⟩, hp, rfl⟩ := mem_image.mp hm
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hu, _⟩ := mem_product.mp hp
    change Legal u (i+1) at he
    have hodd := odd_child (by omega) he
    obtain ⟨_, _, _, E, ht⟩ := mem_layer.mp (ha hu)
    exact mem_layer.mpr ⟨hlt, hodd, he.2, E + (i+1), ht.letter (by omega) hodd (relation he)⟩
  · refine le_trans ?_ (add_le_add le_rfl (boundary hx hc h))
    rw [sum_filter_add_sum_filter_not, show O = (edges A).image output from rfl,
      sum_image (output_inj ho), edges, sum_filter, sum_product, mul_sum]
    exact sum_le_sum fun u hu => expand (ho u hu).pos (mem_layer.mp (ha hu)).2.2.1

private theorem tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ 6 - a ^ 6 ≤ 6 * (b - a) * b ^ 5 := by
  have hp : 0 ≤ (b-a)^2 * (a^4 + 2*a^3*b + 3*a^2*b^2 + 4*a*b^3 + 5*b^4) := by
    positivity
  linarith only [hp]

private theorem one_weight (u : ℕ) :
    wt (u+1) ≤ 6 * 2 ^ 37 * (root (u+1) - root u) := by
  have h := tangent (root_nonneg u) (root_nonneg (u+1))
  rw [root_pow, root_pow, Nat.cast_succ] at h
  have hv : (val (u+1) : ℝ) < 2 ^ 37 := by exact_mod_cast val_lt (u+1)
  rw [wt, div_le_iff₀ (pow_pos (root_pos (Nat.succ_pos u)) _)]
  linarith only [h,hv]

private theorem total (X : ℕ) : ∑ u ∈ range (X+1), wt u ≤ 6 * 2 ^ 37 * root X := by
  induction X with
  | zero =>
    have hz : val 0 = 0 := val_zero (by decide)
    simpa [wt, hz] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6 * 2 ^ 37) (root_nonneg 0))
  | succ X ih =>
    rw [sum_range_succ]
    linarith only [ih, one_weight X]

private theorem light_mass (X j : ℕ) : ∑ u ∈ layer X j, wt u ≤ 2 ^ 40 * root X := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => wt_nonneg u))
    ((total X).trans (mul_le_mul_of_nonneg_right (by norm_num) (root_nonneg X)))
  exact fun _ hu => mem_range.mpr (Nat.lt_succ_of_lt (mem_layer.mp hu).1)

private theorem tip_mass : 1100000000 ≤ wt 5 := by
  have hp := root_pos (by decide : 0 < 5)
  have hc : root 5 ^ 5 ≤ 4 := by
    apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by norm_num)
    rw [root_fifth]
    norm_num
  rw [wt, val_tip, le_div_iff₀ (by positivity)]
  push_cast
  linarith only [hc]

open Real in
theorem log_root (n : ℕ) : 6 * log (root (3 ^ n)) = (n : ℝ) * log 3 := by
  simpa only [Nat.cast_ofNat, root_pow, Nat.cast_pow, log_pow] using
    (log_pow (root (3 ^ n)) 6).symm

open Real in
private theorem outgrows {n : ℕ} (hn : 10000 ≤ n) :
    2 ^ 40 * root (3 ^ n) ≤ 1.0059 ^ (32 * n) := by
  have hp := root_pos (by positivity : 0 < (3 : ℕ) ^ n)
  have hg : 0.00586 ≤ log 1.0059 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.0059⁻¹)
    rw [log_inv] at h
    linarith only [h]
  have hn' : 10000 ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) n)
  have h3 := mul_le_mul_of_nonneg_left log_three_lt_d9.le (Nat.cast_nonneg (α := ℝ) n)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) hp.ne', log_pow, log_pow]
  push_cast
  linarith only [h1,h3,log_root n,log_two_lt_d9,hn']

private theorem step_growth {a d x y z : ℝ}
    (hi : 1000000000 * y + 100000000 * x ≤ a)
    (hl : 1.0059 * a ≤ d + 98304 * y)
    (hy : 0 ≤ y) (hz : z ≤ y * 1.0058) :
    1000000000 * z + 100000000 * (x * 1.0059) ≤ d := by
  linarith only [hi, hl, hy, hz]

private theorem accumulate {X J t : ℕ} (hx : 5 < X)
    (ht : 2 ^ 23 * (6 : ℝ) ^ t ≤ root X ^ 5)
    (h : ∀ i < J, 2 ^ 23 * ((layer X i).card : ℝ) ≤ root X ^ 5 * 1.0058 ^ t) :
    ∃ A ⊆ layer X J, A.card ≤ 6 ^ J ∧
      1000000000 * 1.0058 ^ min J t + 100000000 * 1.0059 ^ J ≤ ∑ u ∈ A, wt u := by
  induction J with
  | zero =>
    refine ⟨{5}, singleton_subset_iff.mpr (tip hx), by simp, ?_⟩
    norm_num
    exact tip_mass
  | succ j ih =>
    obtain ⟨A, ha, hc, hi⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hbound : 2 ^ 23 * (A.card : ℝ) ≤ root X ^ 5 * 1.0058 ^ min j t := by
      rcases le_total j t with hj | hj
      · have hl : (A.card : ℝ) ≤ (6 : ℝ) ^ t := by
          exact_mod_cast hc.trans (Nat.pow_le_pow_right (by decide) hj)
        have hp := root_nonneg X
        exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans
          (ht.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))
      · rw [min_eq_right hj]
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ha)) (by norm_num)).trans
          (h j (Nat.lt_succ_self j))
    obtain ⟨B, hb, hsize, hl⟩ := take_step (by omega : 0 < X) ha hbound
    refine ⟨B, hb, ?_, ?_⟩
    · rw [pow_succ']
      exact hsize.trans (Nat.mul_le_mul_left _ hc)
    · have hz : (1.0058 : ℝ) ^ min (j+1) t ≤ 1.0058 ^ min j t * 1.0058 := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ]
      exact step_growth hi hl (by positivity) hz

open Real in
private theorem early {n : ℕ} (hn : 10000 ≤ n) :
    2 ^ 23 * (6 : ℝ) ^ (51*n/100) ≤ root (3 ^ n) ^ 5 := by
  let t := 51*n/100
  have hp := root_pos (by positivity : 0 < (3 : ℕ) ^ n)
  have ht : 100 * (t : ℝ) ≤ 51 * n := by
    exact_mod_cast (show 100*t ≤ 51*n by unfold t; omega)
  have hn' : 10000 ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) t)
  have h3 := mul_le_mul_of_nonneg_left log_three_lt_d9.le (Nat.cast_nonneg (α := ℝ) t)
  have h4 := mul_le_mul_of_nonneg_left log_three_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
    show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by positivity) (by positivity)]
  push_cast
  linarith only [ht,hn',h2,h3,h4,log_root n,log_two_lt_d9]

theorem amplified {n : ℕ} (hn : 10000 ≤ n) :
    ∃ j < 32 * n, root (3 ^ n) ^ 5 * 1.0058 ^ (51*n/100) <
      2 ^ 23 * ((layer (3 ^ n) j).card : ℝ) := by
  by_contra! h
  have hx : 5 < 3 ^ n := lt_of_lt_of_le (by decide : 5 < 3 ^ 2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨A,ha,_,hl⟩ := accumulate hx (early hn) h
  have hhi := (sum_le_sum_of_subset_of_nonneg (f := wt) ha
    (fun u _ _ => wt_nonneg u)).trans (light_mass _ _)
  have hp : 0 ≤ (1.0059 : ℝ) ^ (32 * n) := by positivity
  have hq : 0 < (1.0058 : ℝ) ^ min (32*n) (51*n/100) := by positivity
  linarith only [hl, hhi, outgrows hn, hp, hq]

open Real in
theorem log_gain {n : ℕ} (hn : 10000 ≤ n) :
    209 / 250 * (n : ℝ) * log 3 ≤ log (root (3 ^ n) ^ 5 * 1.0058 ^ (51*n/100)) := by
  let t := 51*n/100
  have hp := root_pos (by positivity : 0 < (3 : ℕ) ^ n)
  have hg : 0.00576 ≤ log 1.0058 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.0058⁻¹)
    rw [log_inv] at h
    linarith only [h]
  have ht : 51 * (n : ℝ) ≤ 100 * ((t : ℝ) + 1) := by
    exact_mod_cast (show 51*n ≤ 100*(t+1) by unfold t; omega)
  have hn' : 10000 ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) t)
  have h3 := mul_le_mul_of_nonneg_left log_three_lt_d9.le (Nat.cast_nonneg (α := ℝ) n)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  linarith only [h1,h3,ht,log_root n,hn']

/-- More than X^(209/250) / 2^23 unit vertices at one odd depth, for X = 3^n. -/
theorem many_gain {n : ℕ} (hn : 10000 ≤ n) :
    ∃ j < 32 * n, ((3 : ℝ) ^ n) ^ (209 / 250 : ℝ) <
      2 ^ 23 * ((layer (3 ^ n) j).card : ℝ) := by
  obtain ⟨j,hj,h⟩ := amplified hn
  have hp := root_pos (by positivity : 0 < (3 : ℕ) ^ n)
  refine ⟨j, hj, lt_of_le_of_lt ?_ h⟩
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity), Real.log_pow]
  linarith only [log_gain hn]

/-- The simpler five-sixths estimate with the same depth cap. -/
theorem many {n : ℕ} (hn : 10000 ≤ n) :
    ∃ j < 32 * n, root (3 ^ n) ^ 5 < 2 ^ 30 * ((layer (3 ^ n) j).card : ℝ) := by
  obtain ⟨j,hj,h⟩ := amplified hn
  have hp := root_nonneg (3 ^ n)
  refine ⟨j, hj, lt_of_le_of_lt ?_ (lt_of_lt_of_le h ?_)⟩
  · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

end FourRoute.Ten.Credit
end
