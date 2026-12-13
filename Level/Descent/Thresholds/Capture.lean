module

public import Level.Descent.Thresholds.Arrival
public import Level.Descent.Thresholds.Final
public import Level.Descent.Thresholds.Receiver

/-! The reciprocal sum over possible receivers bounds the original population. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

variable {S E : Finset ℕ} {R n : ℕ}

noncomputable def fee (R : ℕ) : ℝ := (↑(177301 - 54 * R) : ℝ) * 1156800

theorem fee_nonneg (R : ℕ) : 0 ≤ fee R := by unfold fee; positivity

theorem levy (hr : 13 ≤ R) (t : ℕ → ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ S, Arrival x (t x) ∧ f x = advance x (t x) ∧ 2 ^ R ≤ f x) :
    harm S ≤ fee R * harm (S.image f) := by
  rw [harm_groups f (U := S.image f) (fun _ hx => mem_image_of_mem _ hx)]
  conv => rhs; rw [harm,mul_sum]
  refine sum_le_sum fun z hz => ?_
  have hb : 8192 ≤ z ∧ z < 2 ^ 1101 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,he,hw⟩ := h x hx
    exact ⟨(show 8192 ≤ 2 ^ R from Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans hw,
      he ▸ ha.2.2.1⟩
  refine (pin_interval (R := R) hb.1 hb.2 t ?_).trans_eq ?_
  · intro x hx
    obtain ⟨hm,rfl⟩ := mem_filter.mp hx
    obtain ⟨ha,he,hp⟩ := h x hm
    rw [he] at hp ⊢
    exact ⟨ha.2.1,ha.2.2.2.2.2 R hp⟩
  · unfold fee
    ring

noncomputable def charge (n : ℕ) : ℝ :=
  fee (n + 4) * (0.494 * price 27 43 n)

theorem high (hn : 9 ≤ n) (t : ℕ → ℕ)
    (h : ∀ x ∈ S, Arrival x (t x) ∧ 2 ^ (n + 4) ≤ advance x (t x)) :
    harm S ≤ charge n := by
  let f x := advance x (t x)
  apply le_trans (levy (R := n + 4) (by omega) t f (fun x hx =>
    ⟨(h x hx).1,rfl,(h x hx).2⟩))
  refine mul_le_mul_of_nonneg_left (receiver_price (by decide) ?_) (fee_nonneg _)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hp⟩ := h _ hx
  exact ⟨hp,ha.2.2.2.1,ha.2.2.2.2.1⟩

theorem capture (hn : 9 ≤ n) (hr : 13 ≤ R) (h : ∀ x ∈ S, Source x ∧
    ∀ t, Arrival x t → advance x t < 2 ^ (n + 4) →
      2 ^ R ≤ advance x t ∧ advance x t ∈ E) :
    harm S ≤ 0.011 + (charge n + fee R * harm E) := by
  classical
  let U := S.filter fun x => ¬Alert x
  choose! t ht using (show ∀ x ∈ U, ∃ i, Arrival x i from by
    intro x hx
    obtain ⟨hm,he⟩ := mem_filter.mp hx
    exact final_record (h _ hm).1 he)
  let f x := advance x (t x)
  let A (x : ℕ) := 2 ^ (n + 4) ≤ f x
  let V := U.filter fun x => ¬A x
  have hh : harm (U.filter A) ≤ charge n := by
    apply high hn t
    intro x hx
    exact ⟨ht _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have low (x : ℕ) (hx : x ∈ V) : Arrival x (t x) ∧ 2 ^ R ≤ f x ∧ f x ∈ E := by
    obtain ⟨hu,hne⟩ := mem_filter.mp hx
    exact ⟨ht _ hu,(h x (mem_filter.mp hu).1).2 _ (ht _ hu) (lt_of_not_ge hne)⟩
  have hl : harm V ≤ fee R * harm E := by
    apply le_trans (levy hr t f fun x hx => ⟨(low x hx).1,rfl,(low x hx).2.1⟩)
    refine mul_le_mul_of_nonneg_left (harm_sub ?_) (fee_nonneg _)
    exact image_subset_iff.mpr fun x hx => (low x hx).2.2
  rw [harm_parts S Alert,harm_parts U A]
  exact add_le_add (alert_cost fun _ hx => (mem_filter.mp hx).2) (add_le_add hh hl)

theorem above_only (hn : 9 ≤ n)
    (h : ∀ x ∈ S, Source x ∧ ∀ i, 2 ^ (n + 4) ≤ advance x i) :
    harm S ≤ 0.011 + charge n := by
  have hh := capture (S := S) (E := ∅) hn (by decide : 13 ≤ 13)
    (fun x hx => ⟨(h x hx).1, fun i _ hl => False.elim (hl.not_ge ((h x hx).2 i))⟩)
  simpa only [harm,sum_empty,mul_zero,add_zero] using hh

end CollatzLocal.Descent.Record
end
