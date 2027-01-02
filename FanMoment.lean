module
public import FanCore

/-! Elementary laws of the full finite path measure. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset

theorem prob_nn {q : Kernel} (h : Fair q) (x : ℕ) (w : List Bool) :
    0 ≤ prob q x w := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons e w ih => exact mul_nonneg (h.nn x e) (ih _)

theorem prob_good {q : Kernel} (h : Fair q) (x : ℕ) (w : List Bool)
    (hp : 0 < prob q x w) : good x w := by
  induction w generalizing x with
  | nil => trivial
  | cons e w ih =>
    change 0 < q x e * prob q (move x e) w at hp
    exact ⟨h.action x e (pos_of_mul_pos_left hp (prob_nn h _ _)),
           ih _ (pos_of_mul_pos_right hp (h.nn _ _))⟩

theorem mean_step (q : Kernel) (x t : ℕ) (F : List Bool → ℝ) :
    mean q x (t+1) F =
      q x false * mean q (move x false) t (fun w => F (false::w)) +
      q x true * mean q (move x true) t (fun w => F (true::w)) := by
  have hd : Disjoint ((words t).image (List.cons false)) ((words t).image (List.cons true)) := by
    rw [disjoint_left]
    intro w hw hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hw
    simp at hv
  have side (e : Bool) :
      (∑ w ∈ (words t).image (List.cons e), prob q x w * F w) =
        q x e * mean q (move x e) t (fun w => F (e::w)) := by
    rw [sum_image (by intro a _ b _ he; exact (List.cons.inj he).2),mean,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    exact mul_assoc (q x e) (prob q (move x e) w) (F (e::w))
  rw [mean,words,sum_union hd,side,side]

theorem mean_one {q : Kernel} (h : Fair q) (x t : ℕ) :
    mean q x t (fun _ => 1) = 1 := by
  induction t generalizing x with
  | zero => simp [mean,words,prob,mass]
  | succ t ih => rw [mean_step,ih,ih,mul_one,mul_one,h.total]

#print axioms prob_nn
#print axioms prob_good
#print axioms mean_one
#print axioms mean_step
end CollatzLocal.TritCube.Path.Fan
end
end
