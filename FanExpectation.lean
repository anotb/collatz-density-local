module
public import FanInfo
public import FanPrior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The expected price of the address and the change of probability, at each lift. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

variable {q p : Kernel} {W G : ℕ → ℝ} {Q : Bool → ℝ}
  {l t m x : ℕ}

theorem expected_const (h : Fair q) (x t : ℕ) (c : ℝ) :
    mean q x t (fun _ => c) = c := by
  have h1 := mean_one h x t
  simp only [mean,mul_one] at h1
  rw [mean,← sum_mul,h1,one_mul]

theorem expected_add (q : Kernel) (x t : ℕ) (f g : List Bool → ℝ) :
    mean q x t (fun w => f w + g w) = mean q x t f + mean q x t g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem expected_mul (q : Kernel) (x t : ℕ) (c : ℝ) (f : List Bool → ℝ) :
    mean q x t (fun w => c * f w) = c * mean q x t f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expected_mono (h : Fair q) {f g : List Bool → ℝ}
    (hu : ∀ u ∈ words t, good x u → f u ≤ g u) : mean q x t f ≤ mean q x t g := by
  refine sum_le_sum fun u hw => ?_
  rcases (prob_nn h x u).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hu _ hw (prob_good h _ _ hp)) hp.le

theorem expected_baseFee (h : Flow q W p) (hx : x%3 ≠ 0)
    {Cw Cf Cg Cj Cr : ℝ}
    (weight : ∀ y, y%3 ≠ 0 → lg (W y / W x) ≤ Cw)
    (cost : mean q x t (edgeSum (fee p Q) x) ≤ Cf)
    (prior : mean q x t (fun u => -lg (G (rank u))) ≤ Cg)
    (wrap : mean q x t (fun u => (turns l t (x,u):ℝ) + 1) ≤ Cj)
    (over : mean q x t (fun u => lg 3 * ((rank u+m-l:ℕ):ℝ)) ≤ Cr) :
    mean q x t (fun u => baseFee l t m W G p Q (x,u)) ≤
      fixedFee l t + Cw + Cf + Cg + Cj + Cr := by
  have hw : mean q x t (fun u => lg (W (walk x u) / W x)) ≤ Cw := by
    simpa only [expected_const h.toFair] using expected_mono (x := x) (t:=t) h.toFair
      (f:=fun u => lg (W (walk x u) / W x)) (g:=fun _ => Cw)
      (fun u _ hu => weight _ (walk_unit hx hu))
  have hh := add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (le_refl (fixedFee l t)) hw) cost) prior) wrap) over
  simp only [baseFee, mul_comm _ (lg 3),expected_add,expected_const h.toFair] at hh ⊢
  exact hh

theorem expected_geometric (h : Flow q W p) (hx : x%3 ≠ 0) (hm : m ≤ l)
    {Cw Cf w U V C E S : ℝ} {k₀ : ℕ} (hw : 1 < w)
    (weight : ∀ y, y%3 ≠ 0 → lg (W y / W x) ≤ Cw)
    (cost : mean q x t (edgeSum (fee p Q) x) ≤ Cf)
    (up : mean q x t (fun u => w^(rank u)) ≤ U)
    (down : mean q x t (fun u => (w⁻¹)^(rank u)) ≤ V)
    (cap : U / w^k₀ + V / (w⁻¹)^k₀ ≤ C)
    (over : mean q x t (fun u => (21/20:ℝ)^(rank u)) ≤ E)
    (shiftCap : mean q x t (fun u => (num u:ℝ)/2^t) ≤ S) :
    mean q x t (fun u => baseFee l t m W (rankPrior w k₀) p Q (x,u)) ≤
      fixedFee l t + Cw + Cf + lg ((w+1)/(w-1) * C) +
      (2 + ((2:ℝ)^t/3^l)*S) + 8*lg 3*E/(21/20:ℝ)^(l-m) :=
  expected_baseFee h hx weight cost (mean_prior_le h.toFair x t k₀ w U V C hw up down cap)
    (mean_turns_le h.toFair x t l S shiftCap) (mean_overrun_le h.toFair x t m l hm E over)

#print axioms expected_baseFee
#print axioms expected_geometric
end CollatzLocal.TritCube.Path.Fan
end
end
