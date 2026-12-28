module

public import BookingFinal
import all Level.Five.GateNarrowForecastClockLaw

/-!
# The omitted parent clocks

A deficit greater than 1300000 would require a fresh positive
deviation greater than 1200000 to pass the terminal time test.
The maximum fresh precision is eighty million trits. A single
binomial tail estimate therefore covers all the omitted clocks.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Book

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {β : BWord → ℝ} {t j K S q : ℕ}

private theorem late (hq : q ≤ 80000000) (hK : K = d j + q) (hs : S + 1300000 < 2*d j) :
    waitAvg q (finalMark K) S ≤ 1 / 10^20 := by
  let R := 2*q + 1200000
  have h₀ : 1 ≤ R := by unfold R; omega
  have he (n : ℕ) : finalMark K (S + n) + finishBy R (0 + n) ≤ 1 := by
    unfold finalMark clockWindow finishBy R
    split_ifs with h₁ h₂ h₃ <;> first | omega | norm_num
  have h₁ := (final_test K).summable q S
  have h₂ := (finishBy_test R).summable q 0
  have h₃ := Marked.geometric_total q
  have hb : waitAvg q (finalMark K) S + waitAvg q (finishBy R) 0 ≤ 1 := by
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
    (∑ u ∈ family A j with u.length = S, row β t j K u) ≤ 1 / 10^20 := by
  let q := K - d j
  have hq : q ≤ 80000000 := hqu.trans (grid_data hj).1
  have hv : S + 1300000 < 2*d j := lt_of_not_ge fun h => hs ((last_mem hS).mpr h)
  have hcost := late hq (Nat.add_sub_of_le hK).symm hv
  have he := hist_pair A β t j q S (suffixLaw q S (finalMark K))
  have hb : residueAvg q (fun x => hist A β t j q S x * suffixLaw q S (finalMark K) x) ≤
      waitAvg q (finalMark K) S := by
    rw [← suffixLaw_avg (final_test K)]
    refine residueAvg_mono fun x => mul_le_of_le_one_left (suffixLaw_nonneg (final_test K) q S x) ?_
    exact (hist_cap hA hβ ht (by omega) hqu S x).trans (by norm_num)
  rw [he] at hb
  refine (le_of_eq (sum_congr rfl fun u hu => ?_)).trans (hb.trans hcost)
  rw [row,branch,(mem_filter.mp hu).2,← mul_assoc]

theorem omitted (hA : Seed A) (hβ : Weighted A β) (ht : 1 ≤ t)
    (hj : j < 253) (hK : d j ≤ K) (hqu : K - d j ≤ nextQ j) :
    pending A β t j K - clipped A β t j K ≤ 1 / 10^12 := by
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
        (row_cost hA hβ ht hj hK hqu hS hm)
      rw [ite_eq_right (fun h => hm ((mem_filter.mp hu).2 ▸ h)),sub_zero]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hh : ((window j).card : ℝ) ≤ 2^23 := by exact_mod_cast (grid_extra (by omega : j < 256)).1
      linarith only [hh]

#print axioms omitted

end CollatzLocal.Narrow.Fourth.Book
end

