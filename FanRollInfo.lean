module
public import FanRollKL
public import FanExpectation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The contribution of the turns is the code price assigned by H. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Roll
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {q p : Kernel} {W G H : ℕ → ℝ} {Q : Bool → ℝ}
  {A : Finset ℕ} {l t m : ℕ} {ds : List ℕ}

def baseFee (l t m : ℕ) (W G H : ℕ → ℝ) (p : Kernel) (Q : Bool → ℝ) (a : Item) :=
  fixedFee l t + lg (W (walk a.1 a.2) / W a.1) +
    edgeSum (fee p Q) a.1 a.2 + (-lg (G (rank a.2))) +
    (-lg (H (turns l t a))) + ((rank a.2 + m - l : ℕ):ℝ) * lg 3

private theorem lg_reference {F : Item → ℝ} {a : Item} (hG : Prior G) (hH : Prior H) (hf : 0 < F a) :
    lg (refMass l t m G H F a) =
       lg 3 - 1 + lg (G (rank a.2)) + lg (H (turns l t a)) +
       (rank a.2:ℝ)*lg 3 - (l:ℝ)*lg 3 -
       ((rank a.2+m-l:ℕ):ℝ)*lg 3 + lg (F a) := by
  have hg := hG.pos (rank a.2)
  have hp : 0 < (3:ℝ) := by norm_num
  have hh : 0 < (2:ℝ) := by norm_num
  have hturn := hH.pos (turns l t a)
  rw [refMass, lg_mul (by positivity) hf.ne', lg_mul (by positivity) (by positivity),
      lg_mul (by positivity) hturn.ne', lg_mul (by positivity) hg.ne',
      lg_divide hp hh, lg_divide (by positivity) (by positivity),
      lg_mul (by positivity) (by positivity)]
  simp only [lg_pow,lg_two]
  ring

theorem split_info (h : Flow q W p) (hG : Prior G) (hH : Prior H) (hQ : ∀ e, 0 < Q e) (hlen : ds.sum = t)
    {a : Item} (ha : a ∈ live l t A q) (hx : a.1%3 ≠ 0) :
    info l t m A q G H (decode l t A Q ds) a =
    baseFee l t m W G H p Q a + reader l t A Q ds a := by
  obtain ⟨hu,hw,ht⟩ := live_good h.toFair ha
  have hlen' := ht.trans hlen.symm
  have hA : 0 < (A.card:ℝ) :=
    by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨_,hu⟩)
  have hw' := h.product_pos hx hw
  have hy := h.pos _ (walk_unit hx hw)
  have hW := h.pos _ hx
  have hp : 0 < prob q a.1 a.2 := (mem_filter.mp ha).2.1
  have hD : 0 < decode l t A Q ds a := decode_pos hQ hu hlen'
  have hR : 0 < refMass l t m G H (decode l t A Q ds) a := by
    have hh := hG.pos (rank a.2)
    have hturn := hH.pos (turns l t a)
    unfold refMass
    positivity
  rw [info, lg_divide (live_mass ha) hR, lg_reference hG hH hD, lg_decode hQ hu hlen',
    QMass,lg_divide hp hA,h.path hx hw,lg_mul (by positivity) hw'.ne',
    lg_mul (by positivity) (by positivity),lg_pow,baseFee,← h.logFee hQ hx hw,
    fixedFee,reader]
  ring

theorem joint_split (h : Flow q W p) (hG : Prior G) (hH : Prior H) (hQ : ∀ e, 0 < Q e) (hlen : ds.sum = t)
    (hx : ∀ x ∈ A, x%3 ≠ 0) :
    joint q A t (info l t m A q G H (decode l t A Q ds)) =
    joint q A t (baseFee l t m W G H p Q) + joint q A t (reader l t A Q ds) := by
  simp only [joint_live h.toFair l,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [split_info h hG hH hQ hlen ha (hx _ (live_good h.toFair ha).1),mul_add]

theorem expected_baseFee {x : ℕ} (h : Flow q W p) (hx : x%3 ≠ 0)
    {Cw Cf Cg Cj Cr : ℝ}
    (weight : ∀ y, y%3 ≠ 0 → lg (W y / W x) ≤ Cw)
    (cost : mean q x t (edgeSum (fee p Q) x) ≤ Cf)
    (prior : mean q x t (fun u => -lg (G (rank u))) ≤ Cg)
    (wrap : mean q x t (fun u => -lg (H (turns l t (x,u)))) ≤ Cj)
    (over : mean q x t (fun u => lg 3 * ((rank u+m-l:ℕ):ℝ)) ≤ Cr) :
    mean q x t (fun u => baseFee l t m W G H p Q (x,u)) ≤
      fixedFee l t + Cw + Cf + Cg + Cj + Cr := by
  have hw : mean q x t (fun u => lg (W (walk x u) / W x)) ≤ Cw := by
    simpa only [expected_const h.toFair] using expected_mono (x := x) (t:=t) h.toFair
      (f:=fun u => lg (W (walk x u) / W x)) (g:=fun _ => Cw)
      (fun u _ hu => weight _ (walk_unit hx hu))
  have hh := add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (le_refl (fixedFee l t)) hw) cost) prior) wrap) over
  simp only [baseFee, mul_comm _ (lg 3),expected_add,expected_const h.toFair] at hh ⊢
  exact hh

#print axioms joint_split
#print axioms expected_baseFee
end CollatzLocal.TritCube.Path.Fan.Roll
end
end
