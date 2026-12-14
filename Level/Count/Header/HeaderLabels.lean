module

public import Level.Count.Lift.LiftSum
public import Level.Count.Selection.ProfileGeometry
import Mathlib.Data.List.Flatten

/-!
# Assigning row labels after the two fixed corrections

Groups are numbered from one. Removing the corrections leaves all
long rows together with the short rows reserved for the upper window.
The early and late labels use only their own group's multiplicity.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

def labels (g : ℕ) (f : ℕ → ℕ) : List ℕ :=
  (List.range g).flatMap (fun i => List.replicate (f (i + 1)) (i + 1))

theorem labels_succ (g : ℕ) (f : ℕ → ℕ) :
    labels (g + 1) f = labels g f ++ List.replicate (f (g + 1)) (g + 1) := by
  simp [labels, List.range_succ]

theorem labels_length (g : ℕ) (f : ℕ → ℕ) :
    (labels g f).length = Gauss.prefixTotal f g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [labels_succ, List.length_append, List.length_replicate, ih, Gauss.prefixTotal]

private theorem labels_perm {g : ℕ} {f late : ℕ → ℕ}
    (hl : ∀ i, 1 ≤ i → i ≤ g → late i ≤ f i) :
    List.Perm (labels g (fun i => f i - late i) ++ labels g late) (labels g f) := by
  apply List.perm_iff_count.mpr
  intro x
  rw [List.count_append]
  induction g with
  | zero => simp [labels]
  | succ g ih =>
    have h := ih (fun i hi hj => hl i hi (by omega))
    have hk := hl (g + 1) (by omega) (by omega)
    simp only [labels_succ, List.count_append, List.count_replicate]
    split <;> omega

variable {p : Profile} {j : ℕ}

private theorem copies_drop (hr : Gauss.Regular p) :
    (p.copies id).drop 2 = List.replicate (p.short - 2) 0 ++ labels 3 p.mult := by
  have he : List.range 3 = [0, 1, 2] := by decide
  rcases hr.short with h | h <;>
    simp [Profile.copies, h, hr.fourth, labels, he, List.replicate_succ, List.append_assoc]

private theorem drop_length (hr : Gauss.Regular p) :
    ((p.copies id).drop 2).length = p.short - 2 + Gauss.lowTotal p := by
  rw [copies_drop hr, List.length_append, List.length_replicate, labels_length]
  simp [Gauss.prefixTotal, Gauss.lowTotal]

private theorem labels_sublist {a : Gauss.Layout} (hr : Gauss.Regular p)
    (hf : Gauss.Fits p j a) :
    (labels a.groups a.keep).Sublist ((p.copies id).drop 2) := by
  have hs : (labels a.groups a.keep).Sublist (labels a.groups p.mult) := by
    unfold labels
    apply List.Sublist.flatMap_right
    intro i hi
    have ht := List.mem_range.mp hi
    exact (List.replicate_sublist_replicate _).mpr (hf.group (i + 1) (by omega) ht).2.1
  have ht : (labels a.groups p.mult).Sublist (labels 3 p.mult) :=
    (List.range_sublist.mpr hf.groups.2).flatMap _
  rw [copies_drop hr]
  exact (hs.trans ht).trans (List.sublist_append_right _ _)

theorem labels_split {a : Gauss.Layout} {late : ℕ → ℕ}
    (hr : Gauss.Regular p) (hf : Gauss.Fits p j a)
    (hl : ∀ i, 1 ≤ i → i ≤ a.groups → late i ≤ a.keep i) :
    ∃ high : List ℕ, high.length = Gauss.highCount p j ∧
      List.Perm (labels a.groups (fun i => a.keep i - late i) ++ labels a.groups late ++ high)
        ((p.copies id).drop 2) := by
  obtain ⟨high, hp⟩ := (labels_sublist hr hf).exists_perm_append
  refine ⟨high, ?_, ((labels_perm hl).append_right high).trans hp.symm⟩
  have he := hp.length_eq
  rw [drop_length hr, List.length_append, labels_length] at he
  have ht := hf.total
  unfold Gauss.highCount
  omega

theorem labels_zero (hr : Gauss.Regular p) (hj : j ≤ Gauss.lowTotal p) :
    ∃ low high : List ℕ, low.length + j = Gauss.lowTotal p ∧ high.length = Gauss.highCount p j ∧
      low ++ high = (p.copies id).drop 2 := by
  let rows := (p.copies id).drop 2
  let n := Gauss.lowTotal p - j
  refine ⟨rows.take n, rows.drop n, ?_, ?_, List.take_append_drop _ _⟩
  · rw [List.length_take, drop_length hr]
    unfold n
    omega
  · rw [List.length_drop, drop_length hr]
    unfold n Gauss.highCount
    omega

end CollatzLocal.Narrow.LiftReplay
end
