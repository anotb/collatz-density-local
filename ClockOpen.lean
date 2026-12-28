module

public import ClockFlow
import all HalfInitial
import all Level.Five.GateNarrowForecastClockLaw

/-!
# A direct opening for a 31999-clock visit

The lower side of the window at generation 119 is 30060. The forecast
adds 36634 waits. A lower deviation of 1940 and an upper deviation of
10000 leave the clock in a region where the median estimate pays.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active
open Half (State)

set_option maxRecDepth 8192
attribute [local irreducible] family
variable {A : Finset BWord} {β : BWord → ℝ} {t S j K : ℕ}

def first : Design := ⟨31999,19190,by decide,by decide,by decide⟩

theorem dates : d 119 = 260866 ∧ d (119+3) = 297500 ∧ curQ 119 = 36634 :=
  by decide +kernel

noncomputable def initial (S : ℕ) : ℝ :=
  if 2 * 297500 ≤ S + 32000 ∧ S ≤ 2 * 297500 + 58000 then 1 else 0

theorem initial_test : ForecastTest initial := by
  intro S
  unfold initial
  split <;> norm_num

private theorem wide_loss (hs : S ∈ window 119) :
    1 - waitAvg (curQ 119) initial S ≤ 1 / 10^10 := by
  rw [dates.2.2]
  rw [mem_window,dates.1, show lo 119 = 30060 by decide +kernel,
    show hi 119 = 33560 by decide +kernel] at hs
  have hi := waitAvg_interval (t := S) (L := 71327) (R := 83268)
    initial_test 36634 (fun i h₁ h₂ => by rw [initial,ite_eq_left (by omega)])
  have hl := (waitAvg_too_early (n := 36634) (L := 71327) (x := 970)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 26 (by norm_num))
  have hr := (waitAvg_too_late (n := 36634) (L := 83268) (x := 5000)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 26 (by norm_num))
  linarith only [hi,hl,hr]

private theorem wide_row {j : ℕ} (h : State A β t) (hj : j < 256)
    (hs : 1 - waitAvg (curQ j) initial S ≤ 1 / 10^10) :
    residueAvg (curQ j) (fun x => hist A β t j (curQ j) S x * refDensity (curQ j) x) -
    residueAvg (curQ j) (fun x => hist A β t j (curQ j) S x *
      suffixLaw (curQ j) S initial x) ≤ 1 / 10^10 := by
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
    (hjcard : (window j).card ≤ 100000)
    (hc' : ∀ S ∈ window j, 1 - waitAvg (curQ j) initial S ≤ 1 / 10^10) :
    M A β t j ≤ Active.mark A β t j initial + 0.00001 := by
  have he : M A β t j = ∑ S ∈ window j, residueAvg (curQ j) (fun x =>
      hist A β t j (curQ j) S x * refDensity (curQ j) x) := by
    rw [hist_pair_sum h.laws.seed β t hj.le (curQ j)
      (fun _ => refDensity (curQ j))]
    simp only [M,look_zero hl,value_zero,continuation,mul_assoc]
  have hd := sum_le_sum (fun S hS => wide_row h (S := S) hj (hc' S hS))
  rw [sum_sub_distrib,← he,← mark_hist h.laws.seed β t hj.le
    initial,sum_const,nsmul_eq_mul] at hd
  have hc : ((window j).card : ℝ) ≤ 100000 := by
    exact_mod_cast hjcard
  linarith only [hd,hc]

theorem start (h : State A β t) :
    0.975 * total A β t 144 - 0.00001 ≤ Active.clock A β t 119 initial := by
  have size : (window 119).card ≤ 100000 := by
    rw [card_window (by decide)]
    decide +kernel
  have hc : M A β t 119 ≤ Active.mark A β t 119 initial + 0.00001 :=
    broad_at h (by decide) (by decide) size fun _ hs => wide_loss hs
  have ht : total A β t 119 ≤ Active.clock A β t 119 initial + 0.00001 := by
    rw [total,Active.clock]
    linarith only [hc]
  linarith only [ht,initial_mass h]

private theorem included {k n i S : ℕ} (he : k + n = K)
    (ht : 2 * k ≤ S + 32000 ∧ S ≤ 2 * k + 58000)
    (hi : 2*n-1 < i) (hu : i ≤ 2*n + 130000) :
    finalMark first K (S+i) = 1 := by
  have he' : 2 * (K+19190) = 2*k + 2*n + 38380 := by rw [← he]; ring
  simp only [finalMark, first, clockWindow, he']
  rw [ite_eq_left (by omega)]

theorem gain (hl : 297500 ≤ K) (hu : K ≤ 400000000) (S : ℕ) :
    0.499 * initial S ≤ waitAvg (K-297500) (finalMark first K) S := by
  rw [initial]
  split
  · rename_i ht
    have hl' := hl
    rcases hl.eq_or_lt with rfl | hk
    · rw [Nat.sub_self,waitAvg_zero]
      change (0.499 : ℝ) * 1 ≤ clockWindow (297500 + 19190) S
      rw [clockWindow,ite_eq_left (by omega)]
      norm_num
    let n := K-297500
    have hn : 0 < n := by unfold n; omega
    have he : 297500 + n = K := Nat.add_sub_of_le hl'
    have hm := seed_half (h := n) (S := 2*n-1) (by omega)
    rw [← waitAvg_complement] at hm
    have hi := waitAvg_interval (t := S) (L := 2*n-1) (R := 2*n+130000)
      (final_test first K) n (fun _ hi hu => included he ht hi hu)
    have hr := Half.tail n (by unfold n;omega)
    change 0.499 * 1 ≤ waitAvg n (finalMark first K) S
    linarith only [hm,hi,hr]
  rw [mul_zero]
  exact ((final_test first K).avg _ _).1

theorem positive (h : State A β t) (hl : 125 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.00465 ≤ booked A β t j + pending first A β t j K := by
  have ht := transfer first h hl hu hk hK
  have hbase : 297500 ≤ K := dates.2.1.symm.trans_le
    ((d_le (by omega : 119+3 ≤ j+3) (by omega)).trans hk)
  have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
    (Mid.final_date.trans_le (by decide)))
  have hg := clock_scaled h.laws.weighted (by decide : 119 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by decide)) (by norm_num : (0.499 : ℝ) ≤ 1)
    initial_test ((final_test first K).avg _) (gain hbase hmax)
  rw [dates.2.1] at ht
  linarith only [hg,ht,start h,h.floor]

#print axioms start
#print axioms gain
#print axioms positive

end CollatzLocal.Narrow.Fourth.JointClock
end
