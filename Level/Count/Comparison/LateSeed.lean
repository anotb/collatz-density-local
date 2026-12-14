module

public import Level.Five.VisitFuturePotential
public import Level.Five.VisitLowRise
import Level.Five.VisitTailFair
import Level.Five.ParentPair

/-!
# A quarter of a visit from a central clock

Before the last candidate bit, at least half the fair streams fall short
of the terminal count. Each such stream has a first shortfall. Taking
a one at the corresponding candidate bit preserves half of its mass.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five

variable {ℓ : ℝ} {k h T d S : ℕ}

/-- On fewer than 2h bits, at least half the words have fewer than h ones. -/
theorem seed_half (hS : S < 2 * h) :
    1 / 2 ≤ bmass ((allWords S).filter (fun w => ones w < h)) := by
  let U := (allWords S).filter (fun w => ones w < h)
  have hf : Function.Injective (List.map not : BWord → BWord) := by
    intro u v he
    have he' := congrArg (List.map not) he
    simpa [List.map_map, Function.comp_def] using he'
  have hsub : ((allWords S \ U).image (List.map not)) ⊆ U := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hu
    obtain ⟨hw, hbad⟩ := mem_sdiff.mp hw
    have hl := mem_allWords.mp hw
    have hg : h ≤ ones w := le_of_not_gt fun a => hbad (mem_filter.mpr ⟨hw, a⟩)
    have he := (ones_map_not w).trans hl
    exact mem_filter.mpr ⟨mem_allWords.mpr (by simp [hl]), by omega⟩
  have hc : bmass (allWords S \ U) ≤ bmass U := by
    calc
      _ = bmass ((allWords S \ U).image (List.map not)) := by
        rw [bmass, bmass, sum_image hf.injOn]
        simp only [List.length_map]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [mass_complement (show U ⊆ allWords S from filter_subset _ _)] at hc
  change 1 / 2 ≤ bmass U
  linarith only [hc]

private theorem seed_rise (hd : 0 < d) (hb : 0 < lateB ℓ d) (hs : lateB ℓ d ≤ S) :
    bmass (riseAt S ℓ d) = 2 * hitProb d (lateB ℓ d) := by
  rw [hitProb_of_pos hd]
  change bmass (riseAt S ℓ d) = 2 * bmass (visitAt ℓ d)
  rw [riseAt_eq_extend hs, bmass_extend, visitAt_eq_image hb, bmass, bmass,
    sum_image (fun _ _ _ _ he => List.append_cancel_right he), mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [List.length_append, List.length_singleton, pow_succ, mul_inv]
  ring

private theorem seed_cover (hh : 0 < h) :
    bmass ((allWords S).filter (fun w => ones (w.take (lateB ℓ h - 1)) < h)) ≤
      ∑ d ∈ Ioc 0 h, bmass (riseAt S ℓ d) := by
  simp only [riseAt, bmass, sum_filter]
  rw [sum_comm (s := Ioc 0 h)]
  refine sum_le_sum fun w _ => ?_
  have hn (d : ℕ) (_ : d ∈ Ioc 0 h) :
      0 ≤ if ones (w.take (lateB ℓ d - 1)) + 1 = d then ((2 : ℝ) ^ w.length)⁻¹ else 0 :=
    by split <;> positivity
  split
  · rename_i hw
    obtain ⟨d, hd, he⟩ := visit_rise_exists hh (Nat.zero_le _) hw
    have hc := single_le_sum hn hd
    rwa [ite_eq_left he] at hc
  exact sum_nonneg hn

private theorem seed_zero (hh : 0 < h) (hb : 0 < lateB ℓ 0) (hs : lateB ℓ h ≤ 2 * h) :
    1 / 4 ≤ ∑ d ∈ Ioc 0 h, hitProb d (lateB ℓ d) := by
  have hm := VisitFuture.lateB_mono ℓ
  have hp := hb.trans_le (hm hh.le)
  have hc := seed_cover (S := lateB ℓ h) (ℓ := ℓ) hh
  rw [fair_take_mass (Nat.sub_le _ 1) (fun w => ones w < h)] at hc
  have ha := (seed_half (show lateB ℓ h - 1 < 2 * h by omega)).trans hc
  have he : (∑ d ∈ Ioc 0 h, bmass (riseAt (lateB ℓ h) ℓ d)) =
      2 * ∑ d ∈ Ioc 0 h, hitProb d (lateB ℓ d) := by
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd, hu⟩ := mem_Ioc.mp hd
    exact seed_rise hd (hb.trans_le (hm hd.le)) (hm hu)
  linarith only [ha, he]

/-- After a clock strictly before its visit, a terminal time no more than
twice the remaining count away supplies a quarter of a visit in expectation. -/
theorem late_seed_gain (hℓ : 0 ≤ ℓ) (hkh : k < h) (hk : T < lateB ℓ k)
    (hh : lateB ℓ h ≤ T + 2 * (h - k)) :
    1 / 4 ≤ ∑ i ∈ Ioc k h, reachProb ℓ k T i := by
  let z := ℓ + L3 * k - T
  have hz : 0 < z := by
    have hn : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
    have he : (lateB ℓ k : ℝ) < ℓ + L3 * k + 1 :=
      Nat.ceil_lt_add_one (add_nonneg hℓ (mul_nonneg hn (Nat.cast_nonneg k)))
    have ht : (T : ℝ) + 1 ≤ lateB ℓ k := by exact_mod_cast hk
    unfold z
    linarith only [he, ht]
  have hshift (d : ℕ) : lateB z d = lateB ℓ (k + d) - T := by
    rw [lateB, lateB, ← Nat.ceil_sub_natCast, Nat.cast_add]
    unfold z
    congr 1
    ring
  have hb : 0 < lateB z 0 := by simpa [lateB] using Nat.ceil_pos.mpr hz
  have hs : lateB z (h - k) ≤ 2 * (h - k) := by
    rw [hshift, Nat.add_sub_of_le hkh.le]
    omega
  refine (seed_zero (Nat.sub_pos_of_lt hkh) hb hs).trans_eq ?_
  refine sum_bij' (fun i _ => k + i) (fun d _ => d - k) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Ioc] at hi ⊢
    omega
  · intro d hd
    rw [mem_Ioc] at hd ⊢
    omega
  · intro i _
    omega
  · intro d hd
    rw [mem_Ioc] at hd
    omega
  intro i _
  have hi := Nat.le_add_right k i
  have ht := hk.le.trans (VisitFuture.lateB_mono ℓ hi)
  rw [reachProb, ite_eq_left ⟨hi, ht⟩, Nat.add_sub_cancel_left, hshift]

end CollatzLocal.Narrow
end
