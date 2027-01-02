module
public import FanMoment
public import FanCode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The support and the full law give the same expectation for every finite test. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

variable {A : Finset ℕ} {l t : ℕ} {q : Kernel}

def joint (q : Kernel) (A : Finset ℕ) (t : ℕ) (f : Item → ℝ) : ℝ :=
  avg A (fun x => mean q x t (fun w => f (x,w)))

theorem live_good (hq : Fair q) {a : Item} (ha : a ∈ live l t A q) :
    a.1 ∈ A ∧ sound t a := by
  obtain ⟨h,hp,_⟩ := mem_filter.mp ha
  obtain ⟨hx,hw⟩ := mem_product.mp h
  exact ⟨hx,prob_good hq _ _ hp,(mem_words t a.2).mp hw⟩

theorem live_mass {a : Item} (ha : a ∈ live l t A q) : 0 < QMass A q a := by
  obtain ⟨h,hp,_⟩ := mem_filter.mp ha
  have hc := card_pos.mpr (show A.Nonempty from ⟨a.1,(mem_product.mp h).1⟩)
  exact div_pos hp (by exact_mod_cast hc)

theorem joint_live (hq : Fair q) (l : ℕ) (f : Item → ℝ) :
    joint q A t f = ∑ a ∈ live l t A q, QMass A q a * f a := by
  have hsum : (∑ a ∈ live l t A q, QMass A q a * f a) =
      ∑ a ∈ A ×ˢ words t, QMass A q a * f a := by
    apply sum_subset (filter_subset _ _)
    intro a ha hf
    have hc : code l t a.1 < 3^l := Nat.mod_lt _ (by positivity)
    have hn : ¬ 0 < prob q a.1 a.2 :=
      fun hp => hf (mem_filter.mpr ⟨ha,hp,hc⟩)
    rw [QMass, le_antisymm (not_lt.mp hn) (prob_nn hq _ _),zero_div,zero_mul]
  rw [hsum,sum_product,joint,avg,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mean,sum_mul]
  refine sum_congr rfl fun w _ => ?_
  simp only [QMass,div_eq_mul_inv]
  ring

theorem joint_const (hq : Fair q) (hA : A.Nonempty) (t : ℕ) (c : ℝ) :
    joint q A t (fun _ => c) = c := by
  have aux (x : ℕ) : mean q x t (fun _ => c) = c := by
    have h1 := mean_one hq x t
    simp only [mean,mul_one] at h1
    rw [mean,← sum_mul,h1,one_mul]
  have hc : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hA).ne'
  simp only [joint,avg,aux,sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ c hc

theorem live_one (hq : Fair q) (hA : A.Nonempty) (l t : ℕ) :
    ∑ a ∈ live l t A q, QMass A q a = 1 := by
  simpa only [joint_live hq l,mul_one] using joint_const hq hA t 1

theorem joint_le (hA : A.Nonempty) {f : Item → ℝ} {c : ℝ}
    (h : ∀ x ∈ A, mean q x t (fun w => f (x,w)) ≤ c) : joint q A t f ≤ c := by
  rw [joint,avg,div_le_iff₀ (by exact_mod_cast card_pos.mpr hA)]
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

#print axioms joint_live
#print axioms live_one
#print axioms joint_le
end CollatzLocal.TritCube.Path.Fan
end
end
