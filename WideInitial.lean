module

public import HalfFinite
import all Level.Five.GateNarrowForecastClockLaw

/-!
# The initial mark is automatic

Every parent duration at 404308 odd departures is within
[-39842,44094] of the mean. After 61221 more waits the wider
initial mark includes every deviation between -10000 and 10000.
This statement holds for every weighted, decreasing forecast.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Wide

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

open Half (State dates)

set_option maxRecDepth 8192
attribute [local irreducible] family

variable {A : Finset BWord} {β : BWord → ℝ} {t S : ℕ}

noncomputable def initial (S : ℕ) : ℝ :=
  if 2 * 465529 ≤ S + 52000 ∧ S ≤ 2 * 465529 + 58000 then 1 else 0

theorem initial_test : ForecastTest initial := by
  intro S
  unfold initial
  split <;> norm_num

private theorem wide_loss (hs : S ∈ window 129) :
    1 - waitAvg (curQ 129) initial S ≤ 1 / 10^16 := by
  rw [dates.2.2]
  rw [mem_window,dates.1, show lo 129 = 39842 by decide +kernel,
    show hi 129 = 44094 by decide +kernel] at hs
  have hi := waitAvg_interval (t := S) (L := 112441) (R := 132442)
    initial_test 61221 (fun i h₁ h₂ => by rw [initial,ite_eq_left (by omega)])
  have hl := (waitAvg_too_early (n := 61221) (L := 112441) (x := 5000)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 50 (by norm_num))
  have hr := (waitAvg_too_late (n := 61221) (L := 132442) (x := 5000)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 50 (by norm_num))
  linarith only [hi,hl,hr]

private theorem wide_row {j : ℕ} (h : State A β t) (hj : j < 256)
    (hs : 1 - waitAvg (curQ j) initial S ≤ 1 / 10^16) :
    residueAvg (curQ j) (fun x => hist A β t j (curQ j) S x * refDensity (curQ j) x) -
    residueAvg (curQ j) (fun x => hist A β t j (curQ j) S x *
      suffixLaw (curQ j) S initial x) ≤ 1 / 10^16 := by
  have hn : ∀ x, hist A β t j (curQ j) S x ≤ 1 := fun x =>
    (hist_cap h.laws.seed h.laws.weighted h.laws.positive hj
      (cur_le_next hj) S x).trans (by norm_num)
  rw [← residueAvg_sub]
  refine le_trans ?_ ((suffixLaw_gap initial_test (curQ j) S).trans_le hs)
  refine residueAvg_mono fun x => ?_
  rw [← mul_sub]
  exact mul_le_of_le_one_left
    (sub_nonneg.mpr (suffixLaw_le_ref initial_test _ _ _)) (hn x)

private theorem broad_at {j : ℕ} (h : State A β t) (hj : j < 256) (hl : 30 ≤ j)
    (hc' : ∀ S ∈ window j, 1 - waitAvg (curQ j) initial S ≤ 1 / 10^16) :
    M A β t j ≤ Active.mark A β t j initial + 0.000001 := by
  have he : M A β t j = ∑ S ∈ window j, residueAvg (curQ j) (fun x =>
      hist A β t j (curQ j) S x * refDensity (curQ j) x) := by
    rw [hist_pair_sum h.laws.seed β t hj.le (curQ j)
      (fun _ => refDensity (curQ j))]
    simp only [M,look_zero hl,value_zero,continuation,mul_assoc]
  have hd := sum_le_sum (fun S hS => wide_row h (S := S) hj (hc' S hS))
  rw [sum_sub_distrib,← he,← mark_hist h.laws.seed β t hj.le
    initial,sum_const,nsmul_eq_mul] at hd
  have hc : ((window j).card : ℝ) ≤ 2^23 :=
    by exact_mod_cast (grid_extra hj).1
  linarith only [hd,hc]

theorem automatic (h : State A β t) :
    0.997 * total A β t 144 - 0.000001 ≤ Active.clock A β t 129 initial := by
  have hc : M A β t 129 ≤ Active.mark A β t 129 initial + 0.000001 :=
    broad_at h (by decide) (by decide) fun _ hs => wide_loss hs
  have ht : total A β t 129 ≤ Active.clock A β t 129 initial + 0.000001 := by
    rw [total,Active.clock]
    linarith only [hc]
  linarith only [ht,(abs_le.mp h.scale.1).2,(abs_le.mp h.scale.2).1,h.floor]

#print axioms initial_test
#print axioms automatic

end CollatzLocal.Narrow.Fourth.Wide
end
