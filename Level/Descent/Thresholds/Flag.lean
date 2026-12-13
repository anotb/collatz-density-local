module

public import Level.Descent.Thresholds.Middle
public import Level.Descent.Thresholds.Calm
public import Level.Descent.Density.Traffic

/-! The total harmonic cost of the excluded receivers. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

def Flag (z : ℕ) : Prop :=
  (2 ^ 21000 ≤ z ∧ Steep 8 15 z) ∨
  (2 ^ 2100 ≤ z ∧ Steep 3 5 z) ∨
  (2 ^ 1100 ≤ z ∧ Steep 8 13 z) ∨
  (Nat.log 2 z ≤ 238000 ∧ ¬Calm z)

variable {S : Finset ℕ}

theorem alarm_cost (h : ∀ z ∈ S, 128 ≤ z ∧ Nat.log 2 z ≤ 238000 ∧ ¬Calm z) :
    harm S ≤ 6 / 10 ^ 15 := by
  have hg (x : ℕ) (hx : x ∈ S) : Nat.log 2 x ∈ range 238001 :=
    mem_range.mpr (Nat.lt_succ_of_le (h x hx).2.1)
  have hh (n : ℕ) (_ : n ∈ range 238001) :
      harm (S.filter (fun z => Nat.log 2 z = n)) ≤ 1 / (4 * 10 ^ 19) := by
    rcases (S.filter (fun z => Nat.log 2 z = n)).eq_empty_or_nonempty with he|hne
    · rw [he,harm,sum_empty]
      positivity
    obtain ⟨x,hx⟩ := hne
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    have hu := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((show 2 ^ 7 ≤ 128 by decide).trans (h x hx).1)
    apply rank_calm (n := n) (by omega)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact ⟨lt_of_lt_of_le (by decide) (h z hz).1,he,(h z hz).2.2⟩
  exact (harm_total _ hg hh).trans (by rw [card_range]; norm_num)

theorem flag_cost (h : ∀ z ∈ S, 128 ≤ z ∧ Flag z) :
    harm S ≤ 1 / 10 ^ 14 := by
  classical
  let A (z : ℕ) := 2 ^ 21000 ≤ z ∧ Steep 8 15 z
  let B (z : ℕ) := 2 ^ 2100 ≤ z ∧ Steep 3 5 z
  let C (z : ℕ) := 2 ^ 1100 ≤ z ∧ Steep 8 13 z
  let U := S.filter fun z => ¬A z
  let V := U.filter fun z => ¬B z
  have ha : harm (S.filter A) ≤ 1 / 10 ^ 15 :=
    above_weight far_bound fun _ hx => (mem_filter.mp hx).2
  have hb : harm (U.filter B) ≤ 1 / 10 ^ 15 :=
    above_weight middle_bound fun _ hx => (mem_filter.mp hx).2
  have hc : harm (V.filter C) ≤ 2 / 10 ^ 15 :=
    above_weight intermediate fun _ hx => (mem_filter.mp hx).2
  have hd : harm (V.filter fun z => ¬C z) ≤ 6 / 10 ^ 15 := by
    apply alarm_cost
    intro z hz
    obtain ⟨hv,hnc⟩ := mem_filter.mp hz
    obtain ⟨hu,hnb⟩ := mem_filter.mp hv
    obtain ⟨hs,hna⟩ := mem_filter.mp hu
    obtain ⟨hh,hf⟩ := h z hs
    exact ⟨hh,((hf.resolve_left hna).resolve_left hnb).resolve_left hnc⟩
  rw [harm_parts S A, harm_parts U B, harm_parts V C]
  linarith only [ha,hb,hc,hd]

def Alert (x : ℕ) : Prop := ∃ t < 2230000,
  128 ≤ advance x t ∧ Flag (advance x t) ∧ Pinned (advance x t) t x

theorem alert_cost (h : ∀ x ∈ S, Alert x) : harm S ≤ 0.011 := by
  choose! t ht hz hf hv using h
  let f x := advance x (t x)
  have ra (z : ℕ) (hm : z ∈ S.image f) : 128 ≤ z ∧ Flag z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact ⟨hz x hx,hf x hx⟩
  refine le_trans (b := 1097561400000 * harm (S.image f)) ?_
    (by linarith only [flag_cost ra])
  rw [harm_groups f (U := S.image f) (fun _ hx => mem_image_of_mem _ hx)]
  conv => rhs; rw [harm,mul_sum]
  refine sum_le_sum fun z hze => ?_
  have hp := (ra z hze).1
  have hr : rate z ≤ 39 := by unfold rate; split <;> norm_num
  refine (pin_all hp ?_).trans ?_
  · intro x hx
    obtain ⟨hm,rfl⟩ := mem_filter.mp hx
    exact ⟨t x,ht x hm,hv x hm⟩
  · have he : (0 : ℝ) < z := Nat.cast_pos.mpr (by omega)
    field_simp
    linarith

end CollatzLocal.Descent.Record
end
