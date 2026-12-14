module

public import Level.Count.Selection.SelectJoin
public import Level.Count.Selection.SelectSheet

/-!
# Fixed bit cuts and trit endpoints for the 600-trit arm

Cut 45 tests the entire clocked word. Every earlier cut is before
the first allowed clock time and after the preparation.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Five CollatzPosDens CollatzPosDens.Level.FixedTime

def selectBit (i : ℕ) : ℕ :=
  if i < 45 then (317 * (cut600 (i + 1) + 41) + 199) / 200 + 77 else 4223

theorem selectBit_last : selectBit 45 = 4223 := by decide

theorem selectBit_before :
    ∀ i < 45, 1028 ≤ selectBit i ∧ selectBit i < 4088 ∧
      317 * (cut600 (i + 1) + 41) ≤ 200 * (selectBit i - 77) ∧
      cut600 i ≤ cut600 (i + 1) ∧ cut600 (i + 1) ≤ 2359 ∧
      selectBit i ≤ selectBit (i + 1) := by decide +kernel

theorem selectBit_order : Monotone selectBit := by
  apply monotone_nat_of_le_succ
  intro i
  rcases lt_or_ge i 45 with h | h
  · exact (selectBit_before i h).2.2.2.2.2
  simp only [selectBit, ite_eq_right (not_lt.mpr h), ite_eq_right (not_lt.mpr (h.trans (Nat.le_succ i))),
    le_refl]

/-- Composing at the exact residual depth keeps the same density. -/
theorem select_append {Q K k : ℕ} (u v : BWord)
    (hk : K = k + ones v) (hq : Q = K + ones u) (g : ResidueGroup k → ℝ) :
    bT Q k (u ++ v) g = bT Q K u (bT K k v g) := by
  induction u generalizing Q with
  | nil =>
    rw [ones_nil, Nat.add_zero] at hq
    subst Q
    exact funext fun y => (bT_nil_self _ y).symm
  | cons b u ih =>
    have hq' : K + ones u + ones [b] ≤ Q := by
      rw [hq, show b :: u = [b] ++ u by rfl, ones_append]
      omega
    have hk' : K + ones u = k + ones (u ++ v) := by rw [ones_append]; omega
    funext y
    rw [List.cons_append, bT_cons b (u ++ v) hk' hq', bT_cons b u rfl hq', ih rfl]

set_option exponentiation.threshold 2500

/-- Each bound is a mean square before the three penalties. -/
def FitsBands (F : ℕ → ResidueGroup 2359 → ℝ) : Prop :=
  ∀ i < 45, residueAvg 2359 (fun x =>
    detail (cut600 i) (cut600 (i + 1)) (F (selectBit i)) x ^ 2) ≤ budget600 i ^ 2

theorem select_from_cells {F : ℕ → ResidueGroup 2359 → ℝ}
    (hF : ∀ i ≤ 4223, ∀ j, i ≤ j → j ≤ 4223 → ∀ x, F j x ≤ F i x)
    (hm : 8.2 - 0.0000000004 ≤ residueAvg 2359 (F 4223))
    (hu : residueAvg 2359 (F (selectBit 0)) ≤ 8.2)
    (hc : ∀ x, proj 2003 (F 4223) x ≤ 0.376 * 136) (he : FitsBands F) :
    NativeBandBounds cut600 (fun i => F (selectBit i)) 45 := by
  have hmax (i : ℕ) (hi : i ≤ 45) : selectBit i ≤ 4223 :=
    (selectBit_order hi).trans_eq selectBit_last
  have hfirst : ∀ x, F 4223 x ≤ F (selectBit 0) x :=
    hF _ (hmax 0 (by decide)) _ (hmax 0 (by decide)) le_rfl
  refine ⟨cut600_order, cut600_first, cut600_last, ?_,
    hm.trans (residueAvg_mono hfirst), ?_, ?_, ?_⟩
  · intro i hi
    exact hF _ (hmax i hi.le) _ (selectBit_order (Nat.le_succ i)) (hmax (i+1) hi)
  · simp only [selectBit_last]
    linarith only [hm, hu]
  · simpa only [selectBit_last] using hc
  · exact le_trans (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (he i (mem_range.mp hi)) (sq_nonneg _)) budget600_total

end CollatzLocal.Narrow
end
