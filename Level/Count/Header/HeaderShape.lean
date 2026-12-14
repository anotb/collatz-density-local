module

public import Level.Count.Header.HeaderShapeBase
public import Level.Count.Lift.LiftGroup
public import Level.Count.Lift.LiftWindow
public import Level.Count.Shift.ShiftOffers

/-!
# Expansion of the upper window

Use the seven-mark rows first when the allocation calls for them. Both
parts traverse the same window of bits. Projecting a path onto the two
groups preserves all skipped places, so the changes add without a shift.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay
open Gauss

namespace UpperRows

private theorem of_path {n r a d : ℕ} {u q : ℤ} {g : Group n a}
    (h : Path (Group.step r u) d (Group.start n a) g q) (ha : a ≤ r) :
    ∃ z, Move n r a d z ∧ u * (z : ℤ) = q := by
  obtain ⟨z, hz, he⟩ := (Group.written_start n a r 0).advance h ha
  rw [zero_add] at hz
  exact ⟨z, ⟨fun i => a - g.left i, fun _ => Nat.sub_le _ _, hz⟩, by simpa using he⟩

theorem pair_expansion : PairExpansion := by
  intro n m a b r d u v hn hm ha hb ha' hb' hu hv hrad
  have hA := Group.offers (n := n) (cap := a) (r := r) hu hn ha ha'
  have hB := Group.offers (n := m) (cap := b) (r := r) hu hm hb hb'
  let s := (Group.start n a, Group.start m b)
  have hscore : 1000 * (v * sigma d) ≤
      (priorityScore Group.score Group.score s : ℝ) := by
    simpa only [priorityScore, s, Group.score_start, mul_assoc] using hrad
  have h := (hA.priority hB).plan d (mul_nonneg hv (sigma_pos d).le) hscore
  have he := h.expands
  rw [mul_div_cancel_right₀ _ (sigma_pos d).ne'] at he
  refine ⟨_, he, ?_⟩
  intro i j hij
  obtain ⟨t, q, hp, _, hij⟩ := hij
  obtain ⟨rA, rB, hpA, hpB, heq⟩ := hp.priority_split
  obtain ⟨z, hz, huA⟩ := of_path hpA ha'
  obtain ⟨w, hw, huB⟩ := of_path hpB hb'
  refine ⟨z, w, hz, hw, ?_⟩
  rw [Int.natCast_add, mul_add, huA, huB, ← heq]
  exact hij

end UpperRows

theorem high_shape {p : Profile} (hr : Regular p) (x y e j : ℕ) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (hj : highCount p j ≤ highMax p) {u : ℤ} (hu : u % 2 = 1) :
    ∃ A, HighShape p x y (p.width + e) j u A :=
  UpperRows.assemble UpperRows.pair_expansion hr x y e j hx he hj hu

end CollatzLocal.Narrow.LiftReplay
end
