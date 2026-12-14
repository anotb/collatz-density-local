module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite expansion profiles and decomposing a distribution at its mean

Pair an observation below the mean with one above it. Giving each pair
mass proportional to its length recovers the original distribution as
a mixture of two-point distributions, all with the same mean.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open Finset

/-- Scalar conditions on a product-stable expansion profile. -/
structure Shape (F : ℝ → ℝ) : Prop where
  zero : F 0 = 0
  one : F 1 = 1
  mono : MonotoneOn F (Set.Icc 0 1)
  concave : ConcaveOn ℝ (Set.Icc 0 1) F
  interval : ∀ {a b t : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → t ∈ Set.Icc 0 1 →
    F (a + (b - a) * t) ≤ F a + F t * (F b - F a)

variable {α : Type*} {F : ℝ → ℝ}

/-- Every set containing the full image of U has the stated relative size. -/
def Expands (F : ℝ → ℝ) (S : Finset α) (R : α → α → Prop) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ S, (∀ x ∈ U, ∀ y ∈ S, R x y → y ∈ V) →
    F (U.card / (S.card : ℝ)) ≤ V.card / (S.card : ℝ)

theorem Shape.gain {x y : ℝ} (hF : Shape F) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 1) : F y / y ≤ F x / x := by
  have hy' := hx.trans_le hxy
  have hr : x / y ≤ 1 := (div_le_one hy').mpr hxy
  have h := hF.concave.2 (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy'.le, hy⟩)
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (div_nonneg hx.le hy'.le) (sub_nonneg.mpr hr) (by ring)
  simp only [smul_eq_mul, hF.zero, mul_zero, add_zero, div_mul_cancel₀ _ hy'.ne'] at h
  rw [div_le_div_iff₀ hy' hx]
  rw [div_mul_eq_mul_div, div_le_iff₀ hy', mul_comm x] at h
  exact h

/-- A finite mixture of pairs all averaging to p, with the original marginal. -/
theorem paired_mean (S : Finset α) (hs : S.Nonempty) (s : α → ℝ)
    (p : ℝ) (hp : p = (∑ x ∈ S, s x) / S.card) :
    ∃ (T : Finset (α × α)) (w t : α × α → ℝ),
      (∀ q ∈ T, q.1 ∈ S ∧ q.2 ∈ S ∧ s q.1 ≤ s q.2 ∧ t q ∈ Set.Icc 0 1 ∧
        s q.1 + (s q.2 - s q.1) * t q = p ∧ 0 ≤ w q) ∧
      ∀ f : α → ℝ, (∑ q ∈ T, w q * ((1 - t q) * f q.1 + t q * f q.2)) =
        (∑ x ∈ S, f x) / S.card := by
  classical
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have he := (eq_div_iff hn.ne').mp hp
  let L := S.filter fun x => s x ≤ p
  let H := S.filter fun x => ¬s x ≤ p
  let D := ∑ y ∈ H, (s y - p)
  have hl (x : α) (hx : x ∈ L) : s x ≤ p := (mem_filter.mp hx).2
  have hh (y : α) (hy : y ∈ H) : p < s y := lt_of_not_ge (mem_filter.mp hy).2
  have split (f : α → ℝ) : (∑ x ∈ L, f x) + (∑ x ∈ H, f x) = ∑ x ∈ S, f x :=
    sum_filter_add_sum_filter_not S (fun x => s x ≤ p) f
  have balance : (∑ x ∈ L, (p - s x)) = D := by
    have h := split (fun x => s x - p)
    rw [show (∑ x ∈ S, (s x - p)) = 0 by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← he, mul_comm, sub_self]] at h
    rw [show (∑ x ∈ L, (p - s x)) = -∑ x ∈ L, (s x - p) by
      simp only [← sum_neg_distrib, neg_sub]]
    unfold D
    linarith only [h]
  by_cases hH : H.Nonempty
  · have hd : 0 < D := sum_pos (fun y hy => sub_pos.mpr (hh y hy)) hH
    let w (q : α × α) := (s q.2 - s q.1) / (D * S.card)
    let t (q : α × α) := (p - s q.1) / (s q.2 - s q.1)
    refine ⟨L ×ˢ H, w, t, ?_, ?_⟩
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      have h := (hl x hx).trans_lt (hh y hy)
      have hpos := sub_pos.mpr h
      refine ⟨(mem_filter.mp hx).1, (mem_filter.mp hy).1, h.le,
        ⟨div_nonneg (sub_nonneg.mpr (hl x hx)) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub (hh y hy).le le_rfl)⟩, ?_,
        div_nonneg hpos.le (mul_pos hd hn).le⟩
      change s x + (s y - s x) * ((p - s x) / (s y - s x)) = p
      rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]
    · intro f
      calc
        _ = ∑ q ∈ L ×ˢ H, ((s q.2 - p) * f q.1 + (p - s q.1) * f q.2) /
              (D * S.card) := by
          refine sum_congr rfl ?_
          rintro ⟨x,y⟩ hxy
          obtain ⟨hx, hy⟩ := mem_product.mp hxy
          have hpos := sub_pos.mpr ((hl x hx).trans_lt (hh y hy))
          dsimp only [w, t]
          field_simp
          ring
        _ = _ := by
          rw [← sum_div, sum_product]
          simp only [sum_add_distrib, ← sum_mul, ← mul_sum, balance, ← split f]
          change (D * (∑ x ∈ L, f x) + D * (∑ x ∈ H, f x)) /
            (D * S.card) = _
          rw [← mul_add, mul_div_mul_left _ _ hd.ne']
  · obtain ⟨a, ha⟩ := hs
    have hconst (x : α) (hx : x ∈ S) : s x = p := by
      have h₀ : D = 0 := by simp [D, not_nonempty_iff_eq_empty.mp hH]
      have hx' : x ∈ L :=
        mem_filter.mpr ⟨hx, Classical.byContradiction fun h => hH ⟨x, mem_filter.mpr ⟨hx, h⟩⟩⟩
      exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
        (fun y hy => sub_nonneg.mpr (hl y hy))).mp (balance.trans h₀) x hx')).symm
    refine ⟨S ×ˢ {a}, fun _ => 1 / S.card, fun _ => 0, ?_, ?_⟩
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      obtain rfl := mem_singleton.mp hy
      exact ⟨hx, ha, (hconst x hx).le.trans (hconst y ha).ge, ⟨le_rfl, zero_le_one⟩,
        by simp [hconst x hx], by positivity⟩
    · intro f
      rw [sum_product]
      simp only [sum_singleton, sub_zero, one_mul, zero_mul, add_zero, ← mul_sum]
      ring

end CollatzLocal.Narrow.Gauss
end
