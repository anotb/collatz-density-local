module

public import ClockDate
import all Level.Five.GateNarrowForecastClockLaw

/-!
# A last partial block for every intermediate deadline

The shifted window pays the same terminal price. The comparison uses
the original charge of the wider date for all earlier blocks.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock

open Finset CollatzPosDens.Level.FixedTime Five Active
open CollatzPosDens (residueAvg residueAvg_mono)
open Book (Alive stopped stopped_weighted level level_eq hits hits_credit
  lastWindow lastCharge last_card last_mem)

attribute [local irreducible] central family

variable {A : Finset BWord} {α β : BWord → ℝ} {N t j K S q : ℕ} {u : BWord} {c : Design}

noncomputable def finalMark (c : Design) (K : ℕ) := clockWindow (K+c.shift)

theorem final_test (c : Design) (K : ℕ) : ForecastTest (finalMark c K) := clockWindow_test _

noncomputable def row (c : Design) (β : BWord → ℝ) (t j K : ℕ) (u : BWord) :=
  scale * β u * branch t (K - d j) u (finalMark c K)

noncomputable def clipped (c : Design) (A : Finset BWord) (β : BWord → ℝ) (t j K : ℕ) :=
  ∑ u ∈ family A j, if u.length ∈ lastWindow j then row c β t j K u else 0

noncomputable def pending (c : Design) (A : Finset BWord) (β : BWord → ℝ) (t j K : ℕ) :=
  ∑ u ∈ family A j, row c β t j K u

private theorem last_credit (a : Date c N t j) (hu : ones u = d j) {b : ℝ} (hb : b ≤ 1) :
    let K := horizon c N t
    let q := K - d j
    scale * b * branch t q u (finalMark c K) ≤
      scale * (∑ w ∈ hits N t j (2*(K+c.shift)+170000) q q u.length,
        Mid.credit t (q - ones w) (u ++ w)) := by
  let K := horizon c N t
  let q := K - d j
  let V := central q (K+c.shift) u.length
  have hk : d j < K := a.lt
  have he : d j + q = K := Nat.add_sub_of_le hk.le
  have hf (v : BWord) (hv : v ∈ V) :
      v.length ≤ 2*(K+c.shift)+170000 ∧ ones v = q ∧ v.getLast? = some true ∧
      ∃ w, w <+: v ∧ w.getLast? = some true ∧ level N t j u.length ≤ Yv w := by
    obtain ⟨ho,hl,h₁,h₂⟩ := (mem_central (q := q) (K := K+c.shift) (S := u.length)).mp hv
    refine ⟨by omega,ho,hl,v,List.prefix_refl _,hl,?_⟩
    rw [level_eq N t hu,sub_le_iff_le_add', ← Yv_append,Yv,ones_append,hu,ho,he,
      List.length_append,Nat.cast_add]
    have hdesign := c.eq
    have ht : 2 * (K : ℝ) ≤ u.length + (v.length : ℝ) + c.E + 1 := by
      exact_mod_cast (show 2 * K ≤ u.length + v.length + c.E + 1 by omega)
    have hg : crossingLevel N t + c.E + 1 ≤ clockGamma * K := horizon_le N t
    rw [clockGamma] at hg
    linarith only [ht,hg]
  have hm := hits_credit (u := u) (t := t) (le_refl q) hf
  have hz (v : BWord) : Mid.credit t 0 v = rawTerm t v := by
    simp [Mid.credit, CollatzPosDens.refDensity]
  simp only [Nat.sub_self, hz] at hm
  change scale * b * branch t q u (finalMark c K) ≤ _
  rw [branch,finalMark,append_window (Nat.sub_pos_of_lt hk)]
  exact mul_le_mul (mul_le_of_le_one_right scale_pos.le hb)
    hm (sum_nonneg fun _ _ => rawTerm_nonneg _ _) scale_pos.le

theorem Date.last (a : Date c N t j) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t) :
    Wide.Receipt 80000000 N t (d j) (horizon c N t)
      (clipped c A (stopped A α N t) t j (horizon c N t)) (0.376 * lastCharge j) := by
  have hj := a.index
  let K := horizon c N t
  let q := K - d j
  have he : d j + q = K := Nat.add_sub_of_le a.lt.le
  have hw : lastWindow j ⊆ window j := by
    intro S h
    rw [lastWindow,mem_Icc] at h
    rw [mem_window]
    omega
  rw [← last_card (by omega : j < 256)]
  unfold clipped
  have hstep := Wide.stage (D := 2*(K+c.shift)+170000) hA ht hj (le_refl q)
    a.precision (he.le.trans (le_wide c N t)) hw (f := fun u => if u.length ∈ lastWindow j then
      row c (stopped A α N t) t j K u else 0)
  rw [he] at hstep
  refine hstep ?_
  intro u hu
  by_cases hl : u.length ∈ lastWindow j
  · rw [ite_eq_left hl]
    by_cases ha : Alive N t u
    · rw [ite_eq_left (And.intro ha hl)]
      exact last_credit a (family_shape hA (by omega) hu).1
        (stopped_weighted hA hα N t j (by omega) u hu).2
    rw [ite_eq_right (fun h => ha h.1),row,stopped,ite_eq_right ha,mul_zero,zero_mul]
  rw [ite_eq_right hl,ite_eq_right (fun h => hl h.2)]

private theorem late (hq : q ≤ 80000000) (hK : K = d j + q) (hs : S + 1300000 < 2*d j) :
    waitAvg q (finalMark c K) S ≤ 1 / 10^20 := by
  let R := 2*q + 1200000
  have h₀ : 1 ≤ R := by unfold R; omega
  have he (n : ℕ) : finalMark c K (S + n) + finishBy R (0 + n) ≤ 1 := by
    have hdesign := c.eq
    have hmax := c.high
    unfold finalMark clockWindow finishBy R
    split_ifs with h₁ h₂ h₃ <;> first | omega | norm_num
  have h₁ := (final_test c K).summable q S
  have h₂ := (finishBy_test R).summable q 0
  have h₃ := Marked.geometric_total q
  have hb : waitAvg q (finalMark c K) S + waitAvg q (finishBy R) 0 ≤ 1 := by
    rw [waitAvg,waitAvg,← h₁.tsum_add h₂]
    refine ((h₁.add h₂).tsum_le_tsum (fun w => ?_) h₃.summable).trans_eq h₃.tsum_eq
    rw [← mul_add]
    exact mul_le_of_le_one_right (by positivity) (he _)
  have h₄ := waitAvg_too_late (n := q) (x := 600000) h₀ (by norm_num)
    (by unfold R; push_cast; linarith)
  refine (le_sub_iff_add_le.mpr hb).trans (h₄.trans ?_)
  have hh : (R : ℝ) ≤ 161200000 := by exact_mod_cast (show R ≤ 161200000 by unfold R;omega)
  refine (exp_le_pow 60 ?_).trans (by norm_num)
  rw [div_le_iff₀ (Nat.cast_pos.mpr h₀)]
  push_cast
  linarith only [hh]

private theorem row_cost (hA : Seed A) (hβ : Weighted A β) (ht : 1 ≤ t)
    (hj : j < 253) (hK : d j ≤ K) (hqu : K - d j ≤ nextQ j)
    (hS : S ∈ window j) (hs : S ∉ lastWindow j) :
    (∑ u ∈ family A j with u.length = S, row c β t j K u) ≤ 1 / 10^20 := by
  let q := K - d j
  have hq : q ≤ 80000000 := hqu.trans (Wide.grid_data hj).1
  have hv : S + 1300000 < 2*d j := lt_of_not_ge fun h => hs ((last_mem hS).mpr h)
  have hcost := late (c := c) hq (Nat.add_sub_of_le hK).symm hv
  have he := hist_pair A β t j q S (suffixLaw q S (finalMark c K))
  have hb : residueAvg q (fun x => hist A β t j q S x * suffixLaw q S (finalMark c K) x) ≤
      waitAvg q (finalMark c K) S := by
    rw [← suffixLaw_avg (final_test c K)]
    refine residueAvg_mono fun x => mul_le_of_le_one_left (suffixLaw_nonneg (final_test c K) q S x) ?_
    exact (hist_cap hA hβ ht (by omega) hqu S x).trans (by norm_num)
  rw [he] at hb
  refine (le_of_eq (sum_congr rfl fun u hu => ?_)).trans (hb.trans hcost)
  rw [row,branch,(mem_filter.mp hu).2,← mul_assoc]

theorem omitted (hA : Seed A) (hβ : Weighted A β) (ht : 1 ≤ t)
    (hj : j < 253) (hK : d j ≤ K) (hqu : K - d j ≤ nextQ j) :
    pending c A β t j K - clipped c A β t j K ≤ 1 / 10^12 := by
  rw [pending,clipped,← sum_sub_distrib,← sum_fiberwise_of_maps_to
    (s := family A j) (t := window j) (g := List.length)
    (fun _ hu => (family_shape hA (by omega) hu).2.2)]
  calc
    _ ≤ ∑ _S ∈ window j, (1 / 10^20 : ℝ) := by
      refine sum_le_sum fun S hS => ?_
      by_cases hm : S ∈ lastWindow j
      · have hz (u : BWord) (hu : u ∈ (family A j).filter fun v => v.length = S) :
            u.length ∈ lastWindow j := (mem_filter.mp hu).2.symm ▸ hm
        rw [sum_eq_zero (fun u hu => by rw [ite_eq_left (hz u hu),sub_self])]
        positivity
      refine (le_of_eq (sum_congr rfl fun u hu => ?_)).trans
        (row_cost (c := c) hA hβ ht hj hK hqu hS hm)
      rw [ite_eq_right (fun h => hm ((mem_filter.mp hu).2 ▸ h)),sub_zero]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hh : ((window j).card : ℝ) ≤ 2^23 := by exact_mod_cast (grid_extra (by omega : j < 256)).1
      linarith only [hh]

theorem Date.visit (a : Date c N t j) (hU : crossingLevel N t ≤ 149999994)
    (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (ht : 1 ≤ t) (hn : 2 ^ 1200 * t ≤ N)
    (hm : 0.00465 ≤ booked A (stopped A α N t) t j +
      pending c A (stopped A α N t) t j (horizon c N t)) : Visit c.E 120 N t := by
  obtain ⟨J,hj,b⟩ := a.wider hU
  have he := b.early hA hα ht hj
  have hx := he.join (a.last hA hα ht)
    (d_le (Nat.zero_le j) (by have := a.index; omega)) a.lt.le
  have ho := omitted (c := c) hA (stopped_weighted hA hα N t) ht a.index a.lt.le a.precision
  exact receipt_visit hx (by linarith only [hm,ho]) (bill_bound hj b.index) approximation ht hn

#print axioms Date.last
#print axioms omitted
#print axioms Date.visit

end CollatzLocal.Narrow.Fourth.JointClock
end
