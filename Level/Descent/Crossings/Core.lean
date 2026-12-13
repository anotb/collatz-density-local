module

public import Level.Descent.Times.First
public import Level.Descent.Density.Bridge

/-! First landing below an integer level, counting non-arrival as a failure. -/

@[expose] public section
namespace CollatzLocal.Line
open Finset CollatzLocal.Descent CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime
variable {x Y n k : ℕ} {E : Finset ℕ}

def Enters (Y : ℕ) (E : Finset ℕ) (x : ℕ) : Prop :=
  ∃ t, (∀ i < t, Y ≤ advance x i) ∧ advance x t < Y ∧ advance x t ∉ E

def Miss (Y : ℕ) (E : Finset ℕ) (x : ℕ) : Prop :=
  Y ≤ x ∧ ¬ Enters Y E x

theorem enters_shift (hx : Y ≤ x) : Enters Y E x ↔ Enters Y E (tmap x) := by
  have step (i : ℕ) : advance x (i + 1) = advance (tmap x) i :=
    Function.iterate_succ_apply tmap i x
  constructor
  · rintro ⟨_|t, ht, he⟩
    · exact ((not_lt.mpr hx) he.1).elim
    rw [step] at he
    exact ⟨t, fun i hi => by rw [← step]; exact ht _ (by omega), he⟩
  · rintro ⟨t, ht, he⟩
    refine ⟨t + 1, ?_, by rwa [step]⟩
    rintro (_|i) hi
    · exact hx
    rw [step]
    exact ht _ (by omega)

theorem miss_shift (hx : Y ≤ x) (hy : Y ≤ tmap x) : Miss Y E x ↔ Miss Y E (tmap x) := by
  simp only [Miss, hx, hy, true_and, enters_shift hx]

theorem Miss.later {t : ℕ} (h : Miss Y E x) (hf : Stays Y t x) :
    Miss Y E (advance x t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have hs := hf.before (Nat.le_succ t)
    have he := ih hs
    have hy := hf (t + 1) le_rfl
    rw [Slide.add] at hy ⊢
    exact (miss_shift he.1 hy).mp he

def boundary (Y : ℕ) (E : Finset ℕ) := (E.image (fun z => 2 * z)) ∩ Ico Y (2 * Y)

theorem Miss.exit (h : Miss Y E x) (hy : tmap x < Y) : x ∈ boundary Y E := by
  have hs := h.1
  have he : tmap x ∈ E := by
    by_contra hn
    exact h.2 ((enters_shift hs).mpr ⟨0, fun _ hi => (Nat.not_lt_zero _ hi).elim, hy, hn⟩)
  have ht : x = 2 * tmap x := by
    unfold tmap at hy ⊢
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h] at hy ⊢ <;> omega
  exact mem_inter.mpr ⟨mem_image.mpr ⟨_, he, ht.symm⟩, mem_Ico.mpr ⟨hs, by omega⟩⟩

/-- With cutoff one, the stopped test in the weighted estimates includes every
positive starting value. Large trajectories have a last minimum of their
tilted odd counts. Small ones pass the fixed finite test. -/
theorem full (hx : 0 < x) (k : ℕ) : Flag 1 k x := by
  have hs (t : ℕ) : Stays 1 t x := fun i _ => positive hx i
  by_cases h : ∀ i, 128 ≤ advance x i
  · obtain ⟨t, _, ht⟩ := last_cut x h (p := 27) (q := 43) (by decide) (by decide)
    exact ⟨t, hs t, .inl (ht _)⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨u, hu⟩ := Pace.first_hit (lands_sound _ _ (small_numbers _ hi (positive hx i)))
  refine ⟨i + u, hs _, .inl ?_⟩
  rw [Slide.add, show advance (advance x i) u = 1 from hu.1, show Nat.log 2 1 = 0 by decide]
  intro a ha hl
  omega

end CollatzLocal.Line
end
