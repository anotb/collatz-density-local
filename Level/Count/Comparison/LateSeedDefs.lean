module

public import Level.Five.VisitDefs

/-! # Terminal binary visits on an arbitrary count interval -/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five

noncomputable def lateVisits (ℓ : ℝ) (k h : ℕ) : Finset BWord :=
  (Ioc k h).biUnion (visitAt ℓ)

theorem sum_lateVisits {α : Type*} [AddCommMonoid α] (ℓ : ℝ) (k h : ℕ) (f : BWord → α) :
    ∑ w ∈ lateVisits ℓ k h, f w = ∑ i ∈ Ioc k h, ∑ w ∈ visitAt ℓ i, f w := by
  apply sum_biUnion
  intro i _ j _ hij
  refine disjoint_left.mpr fun w hi hj => hij ?_
  exact (mem_visitAt.mp hi).2.1.symm.trans (mem_visitAt.mp hj).2.1

theorem mem_lateVisits {ℓ : ℝ} {k h : ℕ} {w : BWord} :
    w ∈ lateVisits ℓ k h ↔ k < ones w ∧ ones w ≤ h ∧
      w.length = lateB ℓ (ones w) ∧ w.getLast? = some true := by
  rw [lateVisits, mem_biUnion]
  constructor
  · rintro ⟨i, hi, hw⟩
    obtain ⟨hl, rfl, he⟩ := mem_visitAt.mp hw
    exact ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2, hl, he⟩
  · rintro ⟨hl, hu, he, ht⟩
    exact ⟨_, mem_Ioc.mpr ⟨hl, hu⟩, mem_visitAt.mpr ⟨he, rfl, ht⟩⟩

end CollatzLocal.Narrow
end
