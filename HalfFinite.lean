module

public import HalfInitial
public import HalfScale
import all Level.Five.GateNarrowForecastClockLaw

/-!
# A finite one-date test

Use the full family at 404308 ones, followed by any 61221 geometric
waits. The broad interval on total binary duration is [790678,1031058].
The narrower interval is [929098,1031058]. It suffices for the latter
to retain four ninths of the weighted legal mass in the former.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Half

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option maxRecDepth 8192
attribute [local irreducible] family central

variable {A : Finset BWord} {α β : BWord → ℝ} {t S : ℕ}

def suffixes (S : ℕ) := central 61221 430529 S

def retained (S : ℕ) := (suffixes S).filter fun v => 929098 ≤ S + v.length

noncomputable def volume (A : Finset BWord) (α : BWord → ℝ) (t : ℕ)
    (V : ℕ → Finset BWord) :=
  ∑ u ∈ family A 129, extendWeight A α u * ∑ v ∈ V u.length, rawTerm t (u ++ v)

def Probe (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) : Prop :=
  4 * volume A α t suffixes ≤ 9 * volume A α t retained

attribute [local irreducible] suffixes retained volume

theorem mem_suffixes {v : BWord} :
    v ∈ suffixes S ↔ ones v = 61221 ∧ v.getLast? = some true ∧
      790678 ≤ S + v.length ∧ S + v.length ≤ 1031058 := by
  rw [suffixes,mem_central]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,h₂,by omega,by omega⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨h₁,h₂,by omega,by omega⟩

theorem mem_retained {v : BWord} :
    v ∈ retained S ↔ ones v = 61221 ∧ v.getLast? = some true ∧
      929098 ≤ S + v.length ∧ S + v.length ≤ 1031058 := by
  rw [retained,mem_filter,mem_suffixes]
  constructor
  · rintro ⟨⟨h₁,h₂,_,h₄⟩,h₃⟩
    exact ⟨h₁,h₂,h₃,h₄⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨⟨h₁,h₂,by omega,h₄⟩,h₃⟩

private theorem wide_loss (hs : S ∈ window 129) :
    1 - waitAvg (curQ 129) (clockWindow 430529) S ≤ 1 / 10^16 := by
  rw [dates.2.2]
  rw [mem_window,dates.1, show lo 129 = 39842 by decide +kernel,
    show hi 129 = 44094 by decide +kernel] at hs
  have hi := waitAvg_interval (t := S) (L := 102441) (R := 142442)
    (clockWindow_test 430529) 61221 (fun i h₁ h₂ => by rw [clockWindow,ite_eq_left (by omega)])
  have hl := (waitAvg_too_early (n := 61221) (L := 102441) (x := 10000)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 50 (by norm_num))
  have hr := (waitAvg_too_late (n := 61221) (L := 142442) (x := 10000)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 50 (by norm_num))
  linarith only [hi,hl,hr]

private theorem wide_row {j : ℕ} (h : State A β t) (hj : j < 256)
    (hs : 1 - waitAvg (curQ j) (clockWindow 430529) S ≤ 1 / 10^16) :
    residueAvg (curQ j) (fun x => hist A β t j (curQ j) S x * refDensity (curQ j) x) -
    residueAvg (curQ j) (fun x => hist A β t j (curQ j) S x *
      suffixLaw (curQ j) S (clockWindow 430529) x) ≤ 1 / 10^16 := by
  have hn : ∀ x, hist A β t j (curQ j) S x ≤ 1 := fun x =>
    (hist_cap h.laws.seed h.laws.weighted h.laws.positive hj
      (cur_le_next hj) S x).trans (by norm_num)
  rw [← residueAvg_sub]
  refine le_trans ?_ ((suffixLaw_gap (clockWindow_test 430529) (curQ j) S).trans_le hs)
  refine residueAvg_mono fun x => ?_
  rw [← mul_sub]
  exact mul_le_of_le_one_left
    (sub_nonneg.mpr (suffixLaw_le_ref (clockWindow_test 430529) _ _ _)) (hn x)

private theorem broad_at {j : ℕ} (h : State A β t) (hj : j < 256) (hl : 30 ≤ j)
    (hc' : ∀ S ∈ window j, 1 - waitAvg (curQ j) (clockWindow 430529) S ≤ 1 / 10^16) :
    M A β t j ≤ Active.mark A β t j (clockWindow 430529) + 0.000001 := by
  have he : M A β t j = ∑ S ∈ window j, residueAvg (curQ j) (fun x =>
      hist A β t j (curQ j) S x * refDensity (curQ j) x) := by
    rw [hist_pair_sum h.laws.seed β t hj.le (curQ j)
      (fun _ => refDensity (curQ j))]
    simp only [M,look_zero hl,value_zero,continuation,mul_assoc]
  have hd := sum_le_sum (fun S hS => wide_row h (S := S) hj (hc' S hS))
  rw [sum_sub_distrib,← he,← mark_hist h.laws.seed β t hj.le
    (clockWindow 430529),sum_const,nsmul_eq_mul] at hd
  have hc : ((window j).card : ℝ) ≤ 2^23 :=
    by exact_mod_cast (grid_extra hj).1
  linarith only [hd,hc]

theorem broad (h : State A β t) :
    M A β t 129 ≤ Active.mark A β t 129 (clockWindow 430529) + 0.000001 :=
  broad_at h (by decide) (by decide) fun _ hs => wide_loss hs

private theorem branch_zero {F : ℕ → ℝ} (hf : ForecastTest F) (t : ℕ) (w : BWord) :
    branch t 0 w F = rawTerm t w * F w.length := by
  rw [← (branch_sum hf t 0 w).tsum_eq,
    tsum_eq_single (⟨[],rfl⟩ : {w : Word | w.length = 0})]
  · simp [bexp]
  intro v hv
  exact (hv (Subtype.ext (List.length_eq_zero_iff.mp v.2))).elim

private theorem broad_volume (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) :
    Active.mark A (extendWeight A α) t 129 (clockWindow 430529) =
      Active.scale * volume A α t suffixes := by
  rw [mark_window (by rw [dates.2.2];decide : 0 < curQ 129), dates.2.2, volume, mul_sum]
  exact sum_congr rfl fun u _ => by rw [suffixes,mul_assoc]

private theorem retained_volume (h : State A (extendWeight A α) t) :
    Active.scale * volume A α t retained ≤ Active.mark A (extendWeight A α) t 129 initial := by
  rw [mark_as_branches,volume,mul_sum,dates.2.2]
  refine sum_le_sum fun u hu => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg Active.scale_pos.le (h.laws.weighted 129 (by decide) u hu).1)
  have hv (v : BWord) (hv : v ∈ retained u.length) :=
    And.intro (mem_retained.mp hv).1 (mem_retained.mp hv).2.1
  have hb := branch_cut initial_test t 0 u hv
  rw [Nat.add_zero] at hb
  refine (le_of_eq (sum_congr rfl fun v hv => ?_)).trans hb
  obtain ⟨_,_,h₁,h₂⟩ := mem_retained.mp hv
  rw [branch_zero initial_test,List.length_append,initial,ite_eq_left (by omega),mul_one]

theorem Probe.mark (hp : Probe A α t) (h : State A (extendWeight A α) t) :
    4 * total A (extendWeight A α) t 129 ≤
      9 * Active.clock A (extendWeight A α) t 129 initial + 0.000004 := by
  have hh := mul_le_mul_of_nonneg_left hp Active.scale_pos.le
  have hb := broad h
  rw [broad_volume] at hb
  have hz := booked_zero (extendWeight_inherited h.laws.seed α) t (by decide : 129 ≤ 256)
  rw [total,Active.clock,hz]
  linarith only [hh,hb,retained_volume h]

#print axioms mem_suffixes
#print axioms mem_retained
#print axioms Probe.mark

end CollatzLocal.Narrow.Fourth.Half
end
