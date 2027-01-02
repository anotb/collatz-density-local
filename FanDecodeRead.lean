module
public import FanDecodeStep
import Mathlib.Tactic.Positivity

/-! Backward block induction. At the empty word the equation determines the full code. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset Predict
set_option maxHeartbeats 1400000

namespace Prefix

variable {A : Finset ℕ} {r : ℕ → ℕ} {Q : Bool → ℝ}
  {i d k Z J : ℕ} {S : Finset Item} {ds : List ℕ}

private theorem leaf (inj : ∀ x ∈ A, ∀ y ∈ A, r x = r y → x=y)
    (h : ∀ a ∈ S, Node A r i 0 k Z J a) :
    (∑ a ∈ S, value A r Q i [] a) ≤ slots A r i Z J := by
  rcases S.eq_empty_or_nonempty with he|⟨a,ha⟩
  · rw [he,sum_empty]
    exact slots_nonneg _ _ _ _ _
  have hn (c : Item) (hc : c ∈ S) : c.2 = [] := List.length_eq_zero_iff.mp (h c hc).len
  have heq (c : Item) (hc : c ∈ S) : r c.1 + J = Z := by
    simpa only [hn c hc,num,mul_zero,add_zero] using (h c hc).eqn
  have he : S = {a} := by
    ext c
    rw [mem_singleton]
    constructor
    · intro hc
      have hr := Nat.add_right_cancel ((heq c hc).trans (heq a ha).symm)
      exact Prod.ext (inj _ (h c hc).mem _ (h a ha).mem hr) ((hn c hc).trans (hn a ha).symm)
    · rintro rfl
      exact ha
  have hmem : a.1 ∈ cohort A r i (pin i Z J) :=
    mem_filter.mpr ⟨(h a ha).mem, (pin_code (h a ha).eqn).symm⟩
  have hp : 1 ≤ (cohort A r i (pin i Z J)).card := card_pos.mpr ⟨_,hmem⟩
  rw [he,sum_singleton,slots]
  simp only [value,hn a ha,List.sum_nil,pow_zero,qprod,List.map_nil,List.prod_nil,
    one_mul,denom,div_one]
  exact_mod_cast hp

private theorem combine (hQ : ∀ e, 0 < Q e) (hd : d ≤ 2)
    (h : ∀ a ∈ S, Node A r i (d+ds.sum) k Z J a) (u : List Bool)
    (hu : ∀ a ∈ S, block ds.sum a = u)
    (ht : (∑ c ∈ S.image (cut ds.sum), value A r Q (i+d) ds c) ≤
      slots A r (i+d) (nextZ i k Z u) J) :
    (∑ a ∈ S, value A r Q i (d::ds) a * pool A r Q i d k Z J) ≤
      2^d * (qprod Q u * slots A r (i+d) (nextZ i k Z u) J) * slots A r i Z J := by
  have hinj : Set.InjOn (cut ds.sum) (↑S : Set Item) :=
    fun a ha c hc => cut_inj (hu a ha) (hu c hc)
  rw [sum_image hinj] at ht
  have hp := qprod_pos hQ u
  have hs := slots_nonneg A r i Z J
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hp.le)
      (show (0:ℝ) ≤ 2^d by positivity)) hs
  refine le_trans ?_ h'
  rw [mul_sum,mul_sum,sum_mul]
  exact le_of_eq (sum_congr rfl fun a ha => reweight (h a ha) hd hQ (hu a ha))

theorem budget (inj : ∀ x ∈ A, ∀ y ∈ A, r x = r y → x=y) (hQ : ∀ e, 0 < Q e)
    (hd : ∀ d ∈ ds, d ≤ 2) (h : ∀ a ∈ S, Node A r i ds.sum k Z J a) :
    (∑ a ∈ S, value A r Q i ds a) ≤ slots A r i Z J := by
  induction ds generalizing i k Z S with
  | nil => exact leaf inj h
  | cons d ds ih =>
    simp only [List.sum_cons] at h
    have h0 : d ≤ 2 := hd d List.mem_cons_self
    have h1 : ∀ e ∈ ds, e ≤ 2 := fun e he => hd e (List.mem_cons_of_mem _ he)
    rcases S.eq_empty_or_nonempty with he|⟨a,ha⟩
    · rw [he,sum_empty]
      exact slots_nonneg _ _ _ _ _
    have hp := (h a ha).pool_pos h0 hQ
    have hm : ∀ c ∈ S, block ds.sum c ∈ words d :=
      fun c hc => (mem_words _ _).mpr (h c hc).length_block
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [sum_mul]
    calc
      _ = ∑ u ∈ words d, ∑ c ∈ S with block ds.sum c = u,
          value A r Q i (d::ds) c * pool A r Q i d k Z J :=
        (sum_fiberwise_of_maps_to hm _).symm
      _ ≤ ∑ u ∈ words d, 2^d * (qprod Q u * slots A r (i+d) (nextZ i k Z u) J) *
          slots A r i Z J := by
        refine sum_le_sum ?_
        intro u _
        refine combine hQ h0 (fun c hc => h c (mem_filter.mp hc).1) u
          (fun _ hc => (mem_filter.mp hc).2) ?_
        refine ih (k:=k-rank u) h1 ?_
        intro c hc
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
        obtain ⟨hx',hu⟩ := mem_filter.mp hx
        exact (h x hx').trim hu
      _ = _ := by rw [← sum_mul, ← mul_sum, pool, mul_comm]

#print axioms budget
end Prefix
end CollatzLocal.TritCube.Path.Fan
end
end
