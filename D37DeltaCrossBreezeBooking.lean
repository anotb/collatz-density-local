module
public import D37ClockBooking
import all ClockFinish
import all BookingIntegration
import all ClockMark

/-! A second completion at fee 129. The full original charge on
all crossing dates is retained here. -/
@[expose] public section
namespace CollatzLocal.Narrow.Fourth
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
open Finset CollatzPosDens Five Descent

variable {D : ℕ} {ι : Type*} {P : Finset ι} {q : ι → ℝ} {m : ι → ℕ} {x : ι → ℤ}

structure BreezeAccounts (D : ℕ) (P : Finset ι) (q : ι → ℝ) (m : ι → ℕ) (x : ι → ℤ) : Prop where
  nonneg : ∀ i ∈ P, 0 ≤ q i
  depth : ∀ i ∈ P, m i ≤ D
  booked : 0.00024 - 1 / 10 ^ 12 ≤ ∑ i ∈ P, q i * refDensity (m i) (x i)
  integrate : ∀ f : ResidueGroup D → ℝ, (∀ y, 0 ≤ f y) →
    ∑ i ∈ P, q i * proj (m i) f (x i) ≤ 1029134.184 * residueAvg D f

private theorem breeze_proj_sq (k : ℕ) (f : ResidueGroup D → ℝ) (x : ResidueGroup D) :
    (proj k f x) ^ 2 ≤ proj k (fun y => f y ^ 2) x := by
  let a := proj k f x
  have h := proj_mono k (f := fun y => 2 * a * f y - a ^ 2) (g := fun y => f y ^ 2)
    (fun y => by linarith only [sq_nonneg (a - f y)]) x
  rw [proj_sub, proj_const_mul, proj_const] at h
  dsimp only [a] at h
  linarith only [h]

private theorem BreezeAccounts.first (h : BreezeAccounts D P q m x) {Z : ResidueGroup D → ℝ}
    (he : residueAvg D (fun y => |refDensity D y - Z y|) ≤ 29109 / 10 ^ 15) :
    0.000209 ≤ ∑ i ∈ P, q i * proj (m i) Z (x i) := by
  let f := fun y => |refDensity D y - Z y|
  have hcost := h.integrate f (fun y => abs_nonneg _)
  have hb : (∑ i ∈ P, q i * refDensity (m i) (x i)) -
      (∑ i ∈ P, q i * proj (m i) Z (x i)) ≤ ∑ i ∈ P, q i * proj (m i) f (x i) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i hi)
    have hm := proj_mono (m i) (f := fun y => refDensity D y - Z y) (g := f)
      (fun y => le_abs_self _) (x i)
    rw [proj_sub_apply, ref_proj (h.depth i hi), residueReduction_intCast] at hm
    exact hm
  change residueAvg D f ≤ 29109 / 10 ^ 15 at he
  linarith only [h.booked, hb, hcost, he]

private theorem BreezeAccounts.second (h : BreezeAccounts D P q m x) {Z : ResidueGroup D → ℝ}
    (he : residueAvg D (fun y => Z y ^ 2) ≤ 8065) :
    ∑ i ∈ P, q i * (proj (m i) Z (x i)) ^ 2 ≤ 1029134.184 * 8065 := by
  refine le_trans ?_ ((h.integrate (fun y => Z y ^ 2) (fun y => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num)))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (breeze_proj_sq _ _ _) (h.nonneg i hi)

theorem BreezeAccounts.mass (h : BreezeAccounts D P q m x) (ha : Approximation D) :
    (0.000209 : ℝ) ^ 2 ≤ (∑ i ∈ P, q i) * (1029134.184 * 8065) := by
  obtain ⟨Z,h₂,h₁⟩ := ha
  let f := fun i => proj (m i) Z (x i)
  let a := fun i => Real.sqrt (q i)
  have he (i : ι) (hi : i ∈ P) : a i ^ 2 = q i := Real.sq_sqrt (h.nonneg i hi)
  have hcs := sum_mul_sq_le_sq_mul_sq P a (fun i => a i * f i)
  have hleft : (∑ i ∈ P, a i * (a i * f i)) = ∑ i ∈ P, q i * f i := by
    exact sum_congr rfl fun i hi => by rw [← mul_assoc, ← sq, he i hi]
  have hright : (∑ i ∈ P, (a i * f i) ^ 2) = ∑ i ∈ P, q i * f i ^ 2 := by
    exact sum_congr rfl fun i hi => by rw [mul_pow, he i hi]
  rw [hleft, hright, sum_congr rfl he] at hcs
  exact (pow_le_pow_left₀ (by norm_num) (h.first h₁) 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left (h.second h₂) (sum_nonneg h.nonneg)))

namespace JointClock
open CollatzPosDens.Level.FixedTime Five Active Completion
variable {N t : ℕ} {c : Design}
set_option exponentiation.threshold 2500
private theorem breeze_assemble {A : Finset BWord} (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N)
    (ha : ∀ p ∈ A, Wide.First N t p ∧ ones p + 1 ≤ horizon c N t)
    (hm : 3 / 2 ^ 129 ≤ (573/4096 : ℝ) * ∑ p ∈ A, canonical p) :
    Visit c.E 129 N t := by
  classical
  have hp := Wide.first_free (A := A) (N := N) ht (fun p h => (ha p h).1)
  choose! S hs using fun p h => finish ((ha p h).1.entry ht hN)
    (excess (ha p h).1 (ha p h).2 (crossing_nonneg ht hN)) ht hN
  refine ⟨A.biUnion (fun p => (S p).image (fun v => p ++ v)), ?_, ?_⟩
  · rw [seed_prefix_sum hp]
    rw [mul_sum] at hm
    exact hm.trans (sum_le_sum fun p h => (hs p h).1)
  intro w hw
  obtain ⟨p, ha, hm⟩ := mem_biUnion.mp hw
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
  exact (hs p ha).2 v hv

private theorem breeze_extract {a b : ℕ} {M W : ℝ} (h : Wide.Receipt D N t a b M W) (hm : 0.00024 - 1 / 10 ^ 12 ≤ M)
    (hw : W ≤ 1029134.184) : ∃ (P : Finset CrossingIndex) (q : CrossingIndex → ℝ) (m : CrossingIndex → ℕ),
      (∀ i ∈ P, Wide.First N t i.1 ∧ ones (crossingWord i) ≤ b) ∧
      (∀ i ∈ P, q i ≤ crossingPrice i) ∧ BreezeAccounts D P q m (crossingSource t) := by
  classical
  obtain ⟨P,m,hp,ha,hb⟩ := h
  let R := P.filter fun w => BValid (t : ℚ) w
  have hex (w : BWord) (hr : w ∈ R) : ∃ i, crossingWord i = w ∧ Wide.First N t i.1 :=
    (hp w (mem_filter.mp hr).1).2.2.2 (mem_filter.mp hr).2
  choose! index hi using hex
  have inj : Set.InjOn index (R : Set BWord) := fun x hx y hy he =>
    (hi x hx).1.symm.trans ((congrArg crossingWord he).trans (hi y hy).1)
  have sum (F : ℕ → ℤ → ℝ) :
      (∑ i ∈ R.image index, crossingPrice i * F (m (crossingWord i)) (crossingSource t i)) =
        Active.scale * ∑ w ∈ P, rawTerm t w * F (m w) (bsrc w t).num := by
    have he : (∑ w ∈ R, rawTerm t w * F (m w) (bsrc w t).num) =
        ∑ w ∈ P, rawTerm t w * F (m w) (bsrc w t).num := by
      refine sum_subset (filter_subset _ _) fun w hu hn => ?_
      have hz : ¬ BValid (t : ℚ) w := fun h => hn (mem_filter.mpr ⟨hu,h⟩)
      simp [rawTerm,hz]
    rw [sum_image inj, ← he,mul_sum]
    refine sum_congr rfl fun w hr => ?_
    rw [crossingPrice,crossingSource,(hi w hr).1,rawTerm,ite_eq_left (mem_filter.mp hr).2,Active.scale,
      mul_assoc (3 * 2^65 : ℝ)]
  refine ⟨R.image index, crossingPrice, fun i => m (crossingWord i), ?_, fun _ _ => le_rfl,
    fun i _ => (crossingPrice_pos i).le, ?_, ?_, ?_⟩
  · intro i h
    obtain ⟨w,hr,rfl⟩ := mem_image.mp h
    exact ⟨(hi w hr).2, by rw [(hi w hr).1]; exact (hp w (mem_filter.mp hr).1).2.1⟩
  · intro i h
    obtain ⟨w,hr,rfl⟩ := mem_image.mp h
    rw [(hi w hr).1]
    exact (hp w (mem_filter.mp hr).1).2.2.1
  · rw [sum (fun d y => refDensity d (y : ResidueGroup d))]
    exact hm.trans ha
  intro f hf
  rw [sum (fun d y => proj d f (y : ResidueGroup D))]
  exact (hb f hf).trans (mul_le_mul_of_nonneg_right hw
    (by rw [residueAvg_def]; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => hf x)))

theorem breeze_receipt {a : ℕ} {M W : ℝ}
    (h : Wide.Receipt D N t a (horizon c N t) M W)
    (hm : 0.00024 - 1 / 10 ^ 12 ≤ M) (hw : W ≤ 1029134.184)
    (ha : Approximation D) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) : Visit c.E 129 N t := by
  obtain ⟨P,q,m,hp,hq,hb⟩ := breeze_extract h hm hw
  refine breeze_assemble (A := P.image Prod.fst) ht hN ?_ ?_
  · intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨(hp i hi).1, by rw [← Book.count_word]; exact (hp i hi).2⟩
  have hg := (hb.mass ha).trans (mul_le_mul_of_nonneg_right (grouped_price hq) (by norm_num))
  linarith only [hg]


#print axioms breeze_receipt
end JointClock
end CollatzLocal.Narrow.Fourth
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Breeze
open Finset CollatzPosDens.Level.FixedTime Five Fourth Restart
open CollatzPosDens hiding scale
open Active hiding Seed family Weighted Decreasing Inherited B hist M drops booked total mark clock family_prefix
    family_shape family_head family_sum family_sum_add extendWeight_eq extendWeight_weighted
    extendWeight_inherited inherited_decreasing mem_family weight_tails family_offset one_weighted
    one_inherited B_nonneg M_nonneg drops_nonneg drops_zero booked_nonneg M_le_total total_of_inherited
    descendants_le delay delay_total through_date M_next total_diff hist_nonneg hist_pair hist_pair_sum
    B_hist row_spaced hist_cap M_hist M_next_hist mark_hist booked_zero reset_upper reset_central
    late_input clock_proj mark_as_branches mark_next_le mark_complement clock_next_le mark_window
    clock_scaled
open Fourth.Book (stopped Alive failed_prefix hits level level_eq hits_credit test
  lastWindow last_mem last_card lastCharge level_low level_high)
open Fourth.Wide (Receipt grid_data reachable charge bill)
open Fourth.JointClock (Design finalMark final_test row bill_bound receipt_visit le_wide)

set_option exponentiation.threshold 200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {A U : Finset BWord} {α β : BWord → ℝ} {N t i j D h q K S b : ℕ} {u v w : BWord}
  {f : ResidueGroup D → ℝ} {I : Finset ℕ} {ξ : ℝ} {c : Design}

theorem date_visit (a : JointClock.Date c N t j) (hlow : 129 ≤ j) (hU : crossingLevel N t ≤ 149999994)
    (hA : Seed A) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (ht : 1 ≤ t) (hn : 2 ^ 1200 * t ≤ N)
    (hm : 0.00024 ≤ booked A (stopped A α N t) t j +
      pending c A (stopped A α N t) t j (JointClock.horizon c N t)) : Visit c.E 129 N t := by
  obtain ⟨J,hj,b⟩ := a.wider hU
  have he := early b (hlow.trans hj) hA ha hxi hα ht hj
  have hx := he.join (last a (by omega) hA ha hxi hα ht)
    (d_le (Nat.zero_le j) (by have := a.index; omega)) a.lt.le
  have ho := omitted (c := c) (by omega) hA (stopped_weighted hA hα N t) ht a.index a.lt.le a.precision
  exact JointClock.breeze_receipt hx (by linarith only [hm,ho]) (bill_bound hj b.index) approximation ht hn

#print axioms date_visit
end CollatzLocal.Narrow.DensityRoute.Port.Clock.Breeze
end
