module

public import Level.Five.ChannelCapacity
import Mathlib.Tactic.Abel

/-!
# Conditional independence in a finite translation path

For a law on triples (r,u,v), write s = u + v − r. If new endpoints are
sampled independently given r, the pair laws of (u,r) and (v,r) stay fixed.
The same operation with s in place of r supplies the second comparison.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Joint

open Finset FourRoute Real

abbrev Path (α : Type*) := α → α → α → ℝ

variable {α : Type*} [Fintype α]

noncomputable def left (W : Path α) (u r : α) : ℝ := ∑ v, W r u v
noncomputable def right (W : Path α) (v r : α) : ℝ := ∑ u, W r u v
noncomputable def source (W : Path α) (u : α) : ℝ := ∑ r, left W u r
noncomputable def target (W : Path α) (v : α) : ℝ := ∑ r, right W v r
noncomputable def middle (W : Path α) (r : α) : ℝ := ∑ u, left W u r
noncomputable def entropy (W : Path α) : ℝ := ∑ r, ∑ u, ent (W r u)
noncomputable def jointLeft (W : Path α) : ℝ := ∑ u, ent (left W u)
noncomputable def jointRight (W : Path α) : ℝ := ∑ v, ent (right W v)

def Nonnegative (W : Path α) : Prop := ∀ r u v, 0 ≤ W r u v

/-- Draw the two endpoints independently at each middle state. -/
noncomputable def independent (W : Path α) (r u v : α) : ℝ :=
  (left W u r / middle W r) * right W v r

variable {W : Path α}

theorem Nonnegative.left_le (h : Nonnegative W) (r u : α) : 0 ≤ left W u r :=
  sum_nonneg fun v _ => h r u v

theorem Nonnegative.right_le (h : Nonnegative W) (r v : α) : 0 ≤ right W v r :=
  sum_nonneg fun u _ => h r u v

theorem Nonnegative.middle_le (h : Nonnegative W) (r : α) : 0 ≤ middle W r :=
  sum_nonneg fun u _ => h.left_le r u

theorem Nonnegative.indep (h : Nonnegative W) : Nonnegative (independent W) :=
  fun r u v => mul_nonneg (div_nonneg (h.left_le r u) (h.middle_le r)) (h.right_le r v)

theorem right_sum (W : Path α) (r : α) : ∑ v, right W v r = middle W r := sum_comm

theorem left_independent (h : Nonnegative W) : left (independent W) = left W := by
  funext u r
  change (∑ v, left W u r / middle W r * right W v r) = left W u r
  rw [← mul_sum, right_sum]
  by_cases hr : middle W r = 0
  · have hu : left W u r = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun a _ => h.left_le r a)).mp hr u (mem_univ _)
    simp [hu]
  exact div_mul_cancel₀ _ hr

private theorem divide_sum (f : α → ℝ) (d : ℝ) :
    (∑ u, f u) / d = ∑ u, f u / d := by simp only [div_eq_mul_inv, sum_mul]

theorem right_independent (h : Nonnegative W) : right (independent W) = right W := by
  funext v r
  change (∑ u, left W u r / middle W r * right W v r) = right W v r
  rw [← sum_mul, ← divide_sum, show ∑ u, left W u r = middle W r from rfl]
  by_cases hr : middle W r = 0
  · have hv : right W v r = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun a _ => h.right_le r a)).mp
        ((right_sum W r).trans hr) v (mem_univ _)
    simp [hv]
  rw [div_self hr, one_mul]

private theorem slice_independent (h : Nonnegative W) (r : α) :
    (∑ u, ent (independent W r u)) =
      ent (fun u => left W u r) + massEnt (fun v => right W v r) := by
  have hsplit (u : α) : ent (independent W r u) = negMulLog (left W u r) +
      (left W u r / middle W r) * massEnt (fun v => right W v r) := by
    have hscale : massEnt (independent W r u) =
        (left W u r / middle W r) * massEnt (fun v => right W v r) :=
      massEnt_scale _ _
    have hrow : ∑ v, independent W r u v = left W u r :=
      congrFun (congrFun (left_independent h) u) r
    rw [massEnt, hrow] at hscale
    exact (sub_eq_iff_eq_add'.mp hscale)
  simp_rw [hsplit]
  rw [sum_add_distrib, ← sum_mul, ← divide_sum, show ∑ u, left W u r = middle W r from rfl]
  by_cases hr : middle W r = 0
  · have hz (v : α) : right W v r = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun a _ => h.right_le r a)).mp
        ((right_sum W r).trans hr) v (mem_univ _)
    simp [massEnt, ent, hz]
  rw [div_self hr, one_mul]
  rfl

theorem entropy_independent (h : Nonnegative W) :
    entropy (independent W) = jointLeft W + jointRight W - ent (middle W) := by
  unfold entropy
  simp_rw [slice_independent h, massEnt, right_sum]
  rw [sum_add_distrib, sum_sub_distrib, ← add_sub_assoc]
  unfold jointLeft jointRight ent
  rw [sum_comm (f := fun r u => negMulLog (left W u r)),
    sum_comm (f := fun r v => negMulLog (right W v r))]

variable [AddCommGroup α]

/-- Exchange the two summands in the path. -/
noncomputable def exchange (W : Path α) (s u v : α) : ℝ := W (u + v - s) u v

omit [Fintype α] in
theorem exchange_twice (W : Path α) : exchange (exchange W) = W := by
  funext r u v
  simp [exchange]

theorem exchange_sum (W : Path α) (f : ℝ → ℝ) (u v : α) :
    ∑ s, f (exchange W s u v) = ∑ r, f (W r u v) :=
  Equiv.sum_comp (Equiv.subLeft (u + v)) (fun r => f (W r u v))

theorem source_exchange (W : Path α) : source (exchange W) = source W := by
  funext u
  unfold source left
  rw [sum_comm, sum_comm (f := fun r v => W r u v)]
  exact sum_congr rfl fun v _ => exchange_sum W id u v

theorem target_exchange (W : Path α) : target (exchange W) = target W := by
  funext v
  unfold target right
  rw [sum_comm, sum_comm (f := fun r u => W r u v)]
  exact sum_congr rfl fun u _ => exchange_sum W id u v

theorem entropy_exchange (W : Path α) : entropy (exchange W) = entropy W := by
  unfold entropy ent
  rw [sum_comm, sum_comm (f := fun r u => ∑ v, negMulLog (W r u v))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, sum_comm (f := fun r v => negMulLog (W r u v))]
  exact sum_congr rfl fun v _ => exchange_sum W negMulLog u v

private theorem source_slice (h : Nonnegative W) (u : α) :
    (∑ r, ent (W r u)) + negMulLog (source W u) ≤
      ent (left W u) + ent (left (exchange W) u) := by
  let q (r s : α) := W r u (s + r - u)
  have hsum (r : α) : ∑ s, q r s = left W u r :=
    Equiv.sum_comp ((Equiv.addRight r).trans (Equiv.subRight u)) (W r u)
  have hent (r : α) : ent (q r) = ent (W r u) :=
    Equiv.sum_comp ((Equiv.addRight r).trans (Equiv.subRight u))
      (fun v => negMulLog (W r u v))
  have hmarg : (fun s => ∑ r, q r s) = left (exchange W) u := by
    funext s
    unfold left
    refine Fintype.sum_equiv ((Equiv.addLeft s).trans (Equiv.subRight u)) _ _ fun r => ?_
    change W r u (s + r - u) = W (u + (s + r - u) - s) u (s + r - u)
    rw [show u + (s + r - u) - s = r by abel]
  have hp := sum_massEnt_le (p := q) (fun r s => h _ _ _)
  rw [hmarg] at hp
  simp only [massEnt, hsum, hent, sum_sub_distrib] at hp
  change (∑ r, ent (W r u)) - ent (left W u) ≤
    ent (left (exchange W) u) - negMulLog (source (exchange W) u) at hp
  rw [source_exchange] at hp
  linarith only [hp]

theorem source_inequality (h : Nonnegative W) :
    entropy W + ent (source W) ≤ jointLeft W + jointLeft (exchange W) := by
  have hp := sum_le_sum (s := univ) fun u _ => source_slice h u
  rw [sum_add_distrib, sum_add_distrib, sum_comm] at hp
  exact hp

theorem target_inequality (h : Nonnegative W) :
    entropy W + ent (target W) ≤ jointRight W + jointRight (exchange W) := by
  let V := fun r v u => W r u v
  have hv : Nonnegative V := fun r v u => h r u v
  have he : entropy V = entropy W := by
    unfold entropy ent
    exact sum_congr rfl fun r _ => sum_comm
  have he' : left (exchange V) = right (exchange W) := by
    funext v s
    exact sum_congr rfl fun u _ => by simp only [exchange, V, add_comm v u]
  have hp := source_inequality hv
  rw [he, jointLeft, jointLeft, he'] at hp
  exact hp

end CollatzLocal.Narrow.Joint
end
