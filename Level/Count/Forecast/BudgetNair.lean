module

public import Level.Count.Forecast.BudgetJoint
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Abel

/-!
# Subadditivity of a finite translation capacity

Choose a path law of maximum joint entropy with the given endpoint laws.
Resampling the endpoints independently at either intermediate coordinate
preserves admissibility. Adding the two resulting entropy comparisons
controls the total endpoint entropy by the two middle entropies.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Joint

open Finset FourRoute Real
open scoped Pointwise

variable {α : Type*} [Fintype α] [AddCommGroup α]

structure Admits (A B : Finset α) (p q : α → ℝ) (W : Path α) : Prop where
  nn : Nonnegative W
  src : source W = p
  dst : target W = q
  edge : ∀ r u v, 0 < W r u v → r - u ∈ A ∧ v - r ∈ B

variable {A B : Finset α} {p q : α → ℝ} {W : Path α}

theorem Admits.reversed (h : Admits A B p q W) : Admits B A p q (exchange W) := by
  refine ⟨fun _ _ _ => h.nn _ _ _, (source_exchange W).trans h.src,
    (target_exchange W).trans h.dst, ?_⟩
  intro r u v hp
  obtain ⟨h₁, h₂⟩ := h.edge (u + v - r) u v hp
  rw [show u + v - r - u = v - r by abel] at h₁
  rw [show v - (u + v - r) = r - u by abel] at h₂
  exact ⟨h₂, h₁⟩

theorem Admits.first (h : Admits A B p q W) :
    Transport (fun u r => r - u ∈ A) p (middle W) (left W) := by
  refine ⟨fun u r => h.nn.left_le r u, fun u => congrFun h.src u, fun _ => rfl, ?_⟩
  intro u r hr
  exact sum_eq_zero fun v _ => le_antisymm
    (le_of_not_gt fun hp => hr (h.edge r u v hp).1) (h.nn r u v)

theorem Admits.second (h : Admits A B p q W) :
    Transport (fun r v => v - r ∈ B) (middle W) q (fun r v => right W v r) := by
  refine ⟨fun r v => h.nn.right_le r v, right_sum W, fun v => congrFun h.dst v, ?_⟩
  intro r v hr
  exact sum_eq_zero fun u _ => le_antisymm
    (le_of_not_gt fun hp => hr (h.edge r u v hp).2) (h.nn r u v)

theorem Admits.resample (h : Admits A B p q W) : Admits A B p q (independent W) := by
  refine ⟨h.nn.indep, ?_, ?_, ?_⟩
  · unfold source
    rw [left_independent h.nn]
    exact h.src
  · unfold target
    rw [right_independent h.nn]
    exact h.dst
  intro r u v hp
  unfold independent at hp
  constructor
  · by_contra he
    rw [h.first.support u r he, zero_div, zero_mul] at hp
    exact lt_irrefl _ hp
  · by_contra he
    have hz : right W v r = 0 := h.second.support r v he
    rw [hz, mul_zero] at hp
    exact lt_irrefl _ hp

private theorem feasible_compact (A B : Finset α) (p q : α → ℝ) :
    IsCompact {W : Path α | Admits A B p q W} := by
  classical
  let upper : Path α := fun r u v => if r - u ∈ A ∧ v - r ∈ B then p u else 0
  have hs : Continuous (source : Path α → α → ℝ) := by
    refine continuous_pi fun u => continuous_finsetSum _ fun r _ => ?_
    exact continuous_finsetSum _ fun v _ =>
      (continuous_apply v).comp ((continuous_apply u).comp (continuous_apply r))
  have ht : Continuous (target : Path α → α → ℝ) := by
    refine continuous_pi fun v => continuous_finsetSum _ fun r _ => ?_
    exact continuous_finsetSum _ fun u _ =>
      (continuous_apply v).comp ((continuous_apply u).comp (continuous_apply r))
  let S := {W : Path α | source W = p ∧ target W = q}
  have hc : IsClosed S := (isClosed_eq hs continuous_const).inter (isClosed_eq ht continuous_const)
  have he : {W : Path α | Admits A B p q W} = Set.Icc 0 upper ∩ S := by
    ext W
    constructor
    · intro h
      change Admits A B p q W at h
      refine ⟨⟨h.nn, ?_⟩, h.src, h.dst⟩
      intro r u v
      change W r u v ≤ if r - u ∈ A ∧ v - r ∈ B then p u else 0
      split
      · exact (single_le_sum (s := univ) (fun v _ => h.nn r u v) (mem_univ v)).trans
          (h.first.le_row u r)
      · rename_i hne
        exact le_of_not_gt fun hw => hne (h.edge r u v hw)
    · rintro ⟨⟨h₀,h₁⟩,hs',ht'⟩
      refine ⟨h₀, hs', ht', ?_⟩
      intro r u v hw
      have hu : W r u v ≤ upper r u v := h₁ r u v
      unfold upper at hu
      split at hu
      · assumption
      · exact False.elim (hw.not_ge hu)
  rw [he]
  exact isCompact_Icc.inter_right hc

private theorem maximizing {A B : Finset α} {p q : α → ℝ} {V : Path α}
    (h : Admits A B p q V) :
    ∃ W : Path α, Admits A B p q W ∧
      ∀ U : Path α, Admits A B p q U → entropy U ≤ entropy W := by
  have hc : Continuous (entropy : Path α → ℝ) := by
    refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun u _ => ?_
    exact continuous_ent.comp ((continuous_apply u).comp (continuous_apply r))
  obtain ⟨W, hw, hm⟩ := (feasible_compact A B p q).exists_isMaxOn
    ⟨V, h⟩ hc.continuousOn
  exact ⟨W, hw, fun _ hu => hm hu⟩

theorem middle_entropy (h : Admits A B p q W)
    (hmax : ∀ U : Path α, Admits A B p q U → entropy U ≤ entropy W) :
    ent p + ent q ≤ ent (middle W) + ent (middle (exchange W)) := by
  have ha := hmax _ h.resample
  have hb := hmax _ h.reversed.resample.reversed
  rw [entropy_independent h.nn] at ha
  rw [entropy_exchange, entropy_independent h.reversed.nn] at hb
  have hl := source_inequality h.nn
  have hr := target_inequality h.nn
  rw [h.src] at hl
  rw [h.dst] at hr
  linarith only [ha,hb,hl,hr]

variable [DecidableEq α]

private theorem realize {M : α → α → ℝ}
    (h : Transport (fun u v => v - u ∈ A + B) p q M) :
    ∃ W : Path α, Admits A B p q W := by
  have splitPath (u v : α) : ∃ r : α, 0 < M u v → r - u ∈ A ∧ v - r ∈ B := by
    by_cases hp : 0 < M u v
    · obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_add.mp (h.positive_edge hp)
      refine ⟨u + a, fun _ => ?_⟩
      rw [add_sub_cancel_left, show v - (u + a) = b by
        rw [← sub_sub, ← he, add_sub_cancel_left]]
      exact ⟨ha,hb⟩
    exact ⟨u, fun h' => False.elim (hp h')⟩
  choose f hf using splitPath
  let W : Path α := fun r u v => if f u v = r then M u v else 0
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro r u v
    unfold W
    split
    · exact h.nonneg _ _
    · exact le_rfl
  · funext u
    unfold source left
    rw [sum_comm]
    simpa [W] using h.row u
  · funext v
    unfold target right
    rw [sum_comm]
    simpa [W] using h.col v
  intro r u v hw
  unfold W at hw
  split at hw
  · rename_i e
    rw [← e]
    exact hf u v hw
  · exact False.elim (lt_irrefl _ hw)

/-- Capacity is subadditive on a sum of allowed translation sets. -/
theorem capacity_add (ha : A.Nonempty) (hb : B.Nonempty) (hp : ∀ x, 0 ≤ p x) :
    capacity (A + B) p ≤ capacity A p + capacity B p := by
  obtain ⟨q, M, h, _, he⟩ := exists_capacity (ha.add hb) hp
  obtain ⟨V, hv⟩ := realize h
  obtain ⟨W, hw, hm⟩ := maximizing hv
  rw [he]
  linarith only [middle_entropy hw hm, ent_sub_le_capacity ha hw.first,
    ent_sub_le_capacity hb hw.reversed.first]

end CollatzLocal.Narrow.Joint
end
