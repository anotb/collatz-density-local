module
public import D37RelayCapital
public import D37RelayBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Secondary.Growth
variable {w : ℕ → ℕ → ℕ} {θ : ℝ} {x y : ℕ}

theorem initial_value (s : Support w) (ht : 1≤θ ∧ θ≤3) (hx : x∈roots θ) :
    reward x ≤ wage w θ (first x) := by
  have h := root_iff.mp hx
  rw [wage,(Walk.start h).label_eq ht]
  exact entrance s h

theorem live_value (s : Support w) (ht : 1≤θ ∧ θ≤3) (hy : y ∈ live θ) :
    wage w θ y ≤ wage w θ (up y) +
      (if Take (label θ y) y then wage w θ (first y) else 0) := by
  have h := live_walk hy
  have hn := (mem_filter.mp hy).2
  have hu := balance_at s h.cap hn
  unfold wage
  rw [(Walk.rise h hn).label_eq ht]
  by_cases ha : Take (label θ y) y
  · rw [ite_eq_left ha,(Walk.branch h ha).label_eq ht]
    rwa [ite_eq_left ha] at hu
  · rw [ite_eq_right ha]
    rwa [ite_eq_right ha] at hu

theorem direct_image (θ : ℝ) : Set.InjOn first (roots θ) := by
  intro x hx y hy
  have a := (root_iff.mp hx).1
  have b := (root_iff.mp hy).1
  exact first_inj a.odd a.unit b.odd b.unit

theorem side_image (θ : ℝ) : Set.InjOn first (branch θ) := by
  intro x hx y hy
  exact first_inj (branch_walk hx).odd (mem_filter.mp hx).2.2.1
    (branch_walk hy).odd (mem_filter.mp hy).2.2.1

theorem separated (ht : 1≤θ ∧ θ≤3) :
    Disjoint ((roots θ).image first) ((live θ).image up ∪ (branch θ).image first) ∧
    Disjoint ((live θ).image up) ((branch θ).image first) := by
  constructor
  · refine disjoint_left.mpr ?_
    intro z hz hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hr := (root_iff.mp hx).1
    rcases mem_union.mp hu with h|h
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact disjoint hr.odd hr.unit (live_walk hy).odd he.symm
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      have ha := first_inj (branch_walk hy).odd (mem_filter.mp hy).2.2.1 hr.odd hr.unit he
      subst y
      exact (branch_walk hy).blocked ht _ hr
  · refine disjoint_left.mpr ?_
    intro z hu hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,he⟩ := mem_image.mp hv
    exact disjoint (branch_walk hy).odd (mem_filter.mp hy).2.2.1 (live_walk hx).odd he

theorem included (ht : 1≤θ ∧ θ≤3) :
    (roots θ).image first ∪ ((live θ).image up ∪ (branch θ).image first) ⊆ tree θ := by
  intro z hz
  rcases mem_union.mp hz with hr|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (Walk.start (root_iff.mp hx)).mem ht
  rcases mem_union.mp h with hu|hv
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact (Walk.rise (live_walk hy) (mem_filter.mp hy).2).mem ht
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact (Walk.branch (branch_walk hy) (mem_filter.mp hy).2).mem ht

theorem support_mass (s : Support w) (ht : 1≤θ ∧ θ≤3) :
    ∑ x ∈ roots θ, reward x ≤ ∑ y ∈ leaves θ, ticket y := by
  have h := sum_le_sum_of_subset_of_nonneg (included ht) (f:=wage w θ)
    (fun y _ _ => wage_nn _ _ _)
  rw [sum_union (separated ht).1,sum_union (separated ht).2,
    sum_image (direct_image θ),sum_image up_inj.injOn,sum_image (side_image θ)] at h
  have h₁ := sum_le_sum (s:=roots θ) fun _ hx => initial_value s ht hx
  have h₂ := sum_le_sum (s:=live θ) fun _ hy => live_value s ht hy
  rw [sum_add_distrib,← sum_filter] at h₂
  have ht' : (∑ y ∈ leaves θ, wage w θ y)+(∑ y ∈ live θ, wage w θ y) =
      ∑ y ∈ tree θ, wage w θ y := sum_filter_add_sum_filter_not _ _ _
  have hh : ∑ y ∈ leaves θ, wage w θ y ≤ ∑ y ∈ leaves θ, ticket y :=
    sum_le_sum fun y hy => terminal s (mem_tree (mem_filter.mp hy).1)
  unfold branch at h
  linarith only [h,h₁,h₂,ht',hh]

theorem routes (s : Support w) : Routed := by
  intro θ ht
  refine (add_le_add (support_mass s ht) le_rfl).trans ?_
  rw [← sum_union (leaf_separation ht)]
  exact sum_le_sum_of_subset_of_nonneg (terminal_set ht) fun y _ _ => ticket_nn y

#print axioms separated
#print axioms included
#print axioms support_mass
#print axioms routes
end Secondary.Growth

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
