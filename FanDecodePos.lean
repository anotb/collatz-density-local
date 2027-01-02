module
public import FanDecodeDefs
import Mathlib.Tactic.Positivity

/-! Every true block contributes a positive summand to its denominator. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset Predict

set_option maxHeartbeats 650000

variable {Q : Bool → ℝ} {A : Finset ℕ} {r : ℕ → ℕ} {x i d k : ℕ}
  {u w : List Bool} {ds : List ℕ}

theorem qprod_pos (hQ : ∀ e, 0 < Q e) (v : List Bool) : 0 < qprod Q v := by
  induction v with
  | nil => simp [qprod]
  | cons e v ih =>
    rw [qprod,List.map_cons,List.prod_cons]
    exact mul_pos (hQ e) ih

theorem shift_self (d k y : ℕ) (u : List Bool) : shift d k y u u = y % 2^d := by
  unfold shift
  rw [Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_mod_right]

theorem cohort_pos (r : ℕ → ℕ) (hx : x ∈ A) (i : ℕ) :
    0 < ((cohort A r i (r x % 2^i)).card : ℝ) := by
  have h : x ∈ cohort A r i (r x % 2^i) := mem_filter.mpr ⟨hx,rfl⟩
  exact_mod_cast card_pos.mpr (show (cohort A r i (r x % 2^i)).Nonempty from ⟨_,h⟩)

theorem theta_pos (r : ℕ → ℕ) (hx : x ∈ A) (i d : ℕ) :
    0 < theta A r i d (r x % 2^i) (r x / 2^i % 2^d) := by
  unfold theta
  rw [← Nat.mod_mul, ← Nat.pow_add]
  exact div_pos (cohort_pos r hx _) (cohort_pos r hx _)

theorem D_pos (hQ : ∀ e, 0 < Q e) (hx : x ∈ A) (hu : u.length = d) :
    0 < D A r Q x i d k u := by
  unfold D
  refine mul_pos (by positivity) (sum_pos' ?_ ⟨u,(mem_words d u).mpr hu,?_⟩)
  · intro v _
    exact mul_nonneg (qprod_pos hQ v).le (by unfold theta; positivity)
  · rw [shift_self, Nat.mod_mod]
    exact mul_pos (qprod_pos hQ _) (theta_pos r hx i d)

private theorem lengths (d : ℕ) (hw : w.length = (d::ds).sum) :
    (w.drop ds.sum).length = d ∧ (w.take ds.sum).length = ds.sum := by
  simp only [List.sum_cons] at hw
  rw [List.length_drop,List.length_take]
  omega

theorem denom_pos (hQ : ∀ e, 0 < Q e) (hx : x ∈ A) (hw : w.length = ds.sum) :
    0 < denom A r Q x i ds w := by
  induction ds generalizing i w with
  | nil => simp [denom]
  | cons d ds ih =>
    obtain ⟨hu,hv⟩ := lengths d hw
    rw [denom]
    exact mul_pos (D_pos hQ hx hu) (ih hv)

theorem lg_denom (hQ : ∀ e, 0 < Q e) (hx : x ∈ A) (hw : w.length = ds.sum) :
    lg (denom A r Q x i ds w) = logD A r Q x i ds w := by
  induction ds generalizing i w with
  | nil => simp [denom,lg,logD]
  | cons d ds ih =>
    obtain ⟨hu,hv⟩ := lengths d hw
    rw [denom,logD,lg_mul (D_pos hQ hx hu).ne' (denom_pos hQ hx hv).ne',ih hv]

theorem decode_pos {l t : ℕ} {a : Item} (hQ : ∀ e, 0 < Q e) (hx : a.1 ∈ A)
    (hw : a.2.length = ds.sum) : 0 < decode l t A Q ds a := by
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨_,hx⟩)
  exact div_pos (mul_pos (div_pos (by positivity) hA) (qprod_pos hQ _)) (denom_pos hQ hx hw)

theorem lg_decode {l t : ℕ} {a : Item} (hQ : ∀ e, 0 < Q e) (hx : a.1 ∈ A)
    (hw : a.2.length = ds.sum) :
    lg (decode l t A Q ds a) =
      (t:ℝ) - lg (A.card : ℝ) + lg (qprod Q a.2) - logD A (code l t) Q a.1 0 ds a.2 := by
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨_,hx⟩)
  have hd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : lg (a/b) = lg a - lg b := by
    rw [lg, Real.log_div ha.ne' hb.ne', sub_div]
    rfl
  have ht : 0 < (2:ℝ)^t := by positivity
  have hq := qprod_pos hQ a.2
  rw [decode, hd (mul_pos (div_pos ht hA) hq) (denom_pos hQ hx hw),
    lg_mul (div_pos ht hA).ne' hq.ne', hd ht hA, lg_pow 2 t, lg_two, mul_one, lg_denom hQ hx hw]

#print axioms D_pos
#print axioms lg_decode
end CollatzLocal.TritCube.Path.Fan
end
end
