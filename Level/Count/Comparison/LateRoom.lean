module

public import Level.Count.Comparison.LateSeedDefs
public import Level.Count.Main.Count

/-!
# Terminal weight on an interval of counts

Each terminal word has the unique duration prescribed by its count.
Separating the words at any intermediate count gives an additive
bound with no overlap. At the last count the horizon inequality
bounds the excess for every retained word.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five

noncomputable def lateRoom (t : ℕ) (L : ℝ) (k H : ℕ) : ℝ :=
  ∑ w ∈ lateVisits L k H, if (boff w : ℝ) ≤ 1 then rawTerm t w else 0

theorem lateRoom_nonneg (t : ℕ) (L : ℝ) (k H : ℕ) :
    0 ≤ lateRoom t L k H := by
  unfold lateRoom
  refine sum_nonneg fun w _ => ?_
  split
  · exact rawTerm_nonneg _ _
  exact le_rfl

theorem lateRoom_split {k q : ℕ} (t : ℕ) (L : ℝ) (H : ℕ) (hk : k ≤ q) :
    lateRoom t L k H = lateRoom t L k (min q H) + lateRoom t L q H := by
  have he : Ioc k H = Ioc k (min q H) ∪ Ioc q H := by
    ext i
    simp only [mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Ioc k (min q H)) (Ioc q H) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have h₁ := (mem_Ioc.mp hi).2
    have h₂ := (mem_Ioc.mp hj).1
    omega
  unfold lateRoom
  rw [sum_lateVisits, sum_lateVisits, sum_lateVisits, he, sum_union hd]

theorem lateRoom_zero {k H : ℕ} (t : ℕ) (L : ℝ) (hk : H ≤ k) :
    lateRoom t L k H = 0 := by
  have he : lateVisits L k H = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨hl, hu, _⟩ := mem_lateVisits.mp hw
    omega
  rw [lateRoom, he, sum_empty]

/-- Round the horizon once, leaving the required one unit of slack. -/
theorem lateRoom_horizon {L : ℝ} (hL : 0 ≤ L) :
    ∃ H : ℕ, L + 70498 ≤ clockGamma * (H : ℝ) ∧
      clockGamma * (H : ℝ) ≤ L + 70499 := by
  let H := ⌈(L + 70498) / clockGamma⌉₊
  have hp := clockGamma_pos
  have hl : L + 70498 ≤ (H : ℝ) * clockGamma := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : (H : ℝ) < (L + 70498) / clockGamma + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hh : ((H : ℝ) - 1) * clockGamma ≤ L + 70498 :=
    (le_div_iff₀ hp).mp (by linarith only [hu])
  refine ⟨H, by rwa [mul_comm], ?_⟩
  rw [mul_comm]
  linarith only [hh, clockGamma_bounds.2]

theorem lateRoom_eq (t : ℕ) (L : ℝ) (k H : ℕ) :
    lateRoom t L k H =
      ∑ w ∈ lateVisits L k H with (boff w : ℝ) ≤ 1 ∧ BValid (t : ℚ) w, (bwt w : ℝ) := by
  rw [lateRoom, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases ho : (boff w : ℝ) ≤ 1 <;> simp [rawTerm, ho]

theorem lateRoom_pack {t N k H : ℕ} (ht : 1 ≤ t) (hN : 0 < N) (hL : 0 ≤ clockLevel N t)
    (hH : clockGamma * (H : ℝ) ≤ clockLevel N t + 70499)
    (hm : 0.0001 ≤ 3 * 2 ^ 65 * lateRoom t (clockLevel N t) k H) :
    VisitPack N t := by
  refine ⟨(lateVisits (clockLevel N t) k H).filter
    (fun w => (boff w : ℝ) ≤ 1 ∧ BValid (t : ℚ) w), ?_, ?_⟩
  · rw [← lateRoom_eq]
    refine le_trans (b := 3 / (2 : ℝ) ^ 100) ?_ ?_
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by decide))
    apply (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 3 * 2 ^ 65)).mp
    exact le_trans (by norm_num) hm
  intro w hw
  obtain ⟨hm', ho, hv⟩ := mem_filter.mp hw
  obtain ⟨_, hh, hb, hl⟩ := mem_lateVisits.mp hm'
  have h₁ : clockLevel N t + L3 * ones w ≤ (w.length : ℝ) := by
    rw [hb]
    exact Nat.le_ceil _
  have h₂ : (w.length : ℝ) < clockLevel N t + L3 * ones w + 1 := by
    rw [hb]
    have h₃ : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
    exact Nat.ceil_lt_add_one (add_nonneg hL (mul_nonneg h₃ (Nat.cast_nonneg _)))
  have hword : ClockWord N t w := by
    refine ⟨hv, hl, ho, ?_, ?_⟩ <;> rw [Yv, mul_comm (ones w : ℝ)] <;>
      linarith only [h₁, h₂]
  obtain ⟨hlo, hhi⟩ := hword.weights hN ht
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  refine ⟨hv, hl, ho, by linarith only [hlo, ht'], by linarith only [hhi, ht'], ?_⟩
  have hc := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) clockGamma_pos.le).trans hH
  rw [clockGamma, sub_mul] at hc
  linarith only [hc, h₁]

end CollatzLocal.Narrow
end
