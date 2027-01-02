module
public import FanTideExtra
public import FanTideSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Charging the path likelihood against its own decoder. The mark probabilities cancel. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide

variable {A : Finset ℕ} {l t m : ℕ} {G H : ℕ → ℝ}

private theorem den_bound (A : Finset ℕ) (r : ℕ → ℕ) (x i : ℕ)
    {y : ℕ} {w : List Bool} (hy : y%3 ≠ 0) (hw : good y w) :
    1 / (2:ℝ)^w.length ≤ Read.den A r x i y w := by
  induction w generalizing y with
  | nil => simp [Read.den]
  | cons e w ih =>
    have h := mul_le_mul (Read.B_abs hy hw.1) (Read.signedBias_abs A r x (i+w.length))
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    have hp : 1/2 ≤ 1 + Read.B y e * Read.signedBias A r x (i+w.length) := by
      linarith only [(abs_le.mp h).1]
    rw [Read.den,List.length_cons,pow_succ,show 1/((2:ℝ)^w.length*2)=1/2*(1/2^w.length) by ring]
    exact mul_le_mul hp (ih (next_unit hy hw.1) hw.2) (by positivity)
      (le_trans (by norm_num) hp)

private theorem path_bound {x : ℕ} {w : List Bool} (hx : x%3 ≠ 0) (hw : good x w) :
    edgeProduct maskP x w ≤ 1 := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons e w ih =>
    have hw' := maskW_pos _ (next_unit hx hw.1)
    have h : maskP x e ≤ 1 := by
      apply (div_le_one hw').mpr
      split <;> linarith only [hw',maskH_lower (move x e),maskH_upper (move x e)]
    rw [edgeProduct]
    exact (mul_le_mul_of_nonneg_left (ih (next_unit hx hw.1) hw.2)
      (maskP_pos _ _ hx hw.1).le).trans (by rw [mul_one]; exact h)

private theorem decoder_floor {a : Item} (ha : 0 < A.card)
    (hx : a.1%3 ≠ 0) (hw : good a.1 a.2) (ht : a.2.length=t) :
    (t:ℝ) - lg A.card + lg (edgeProduct maskP a.1 a.2) -
      lg (Read.den A (code l t) a.1 0 a.1 a.2) -
      (if rank a.2+5 ≤ l then 0 else (3:ℝ)*t) ≤ lg (Read.decode l t A a) := by
  have hA : (1:ℝ) ≤ A.card := by exact_mod_cast ha
  have hp := maskFlow.product_pos hx hw
  have hd := Read.den_pos A (code l t) a.1 0 hx hw
  by_cases hc : rank a.2+5 ≤ l
  · rw [ite_eq_left hc, Read.decode_eq A hc,lg_divide (by positivity) hd,
      lg_mul (by positivity) hp.ne',lg_divide (by positivity) (by positivity),
      lg_pow, lg_two]
    linarith only
  · have h₁ := Cash.lg_le (by norm_num) hA
    have h₂ := Cash.lg_le hp (path_bound hx hw)
    have hd' := den_bound A (code l t) a.1 0 hx hw
    rw [ht] at hd'
    have h₃ := Cash.lg_le (by positivity) hd'
    have hone : lg 1 = 0 := by simp [lg]
    rw [ite_eq_right hc,Read.decode_high A hc,lg_divide (by norm_num) (by positivity),
      lg_pow,lg_two]
    rw [lg_divide (by norm_num) (by positivity),lg_pow,lg_two] at h₃
    linarith only [h₁,h₂,h₃,hone]

private theorem lg_reference {F : Item → ℝ} {a : Item} (hG : Prior G) (hH : Prior H) (hf : 0 < F a) :
    lg (Roll.refMass l t m G H F a) =
       lg 3 - 1 + lg (G (rank a.2)) + lg (H (turns l t a)) +
       (rank a.2:ℝ)*lg 3 - (l:ℝ)*lg 3 -
       ((rank a.2+m-l:ℕ):ℝ)*lg 3 + lg (F a) := by
  have hg := hG.pos (rank a.2)
  have hp : 0 < (3:ℝ) := by norm_num
  have hh : 0 < (2:ℝ) := by norm_num
  have hturn := hH.pos (turns l t a)
  rw [Roll.refMass, lg_mul (by positivity) hf.ne', lg_mul (by positivity) (by positivity),
      lg_mul (by positivity) hturn.ne', lg_mul (by positivity) hg.ne',
      lg_divide hp hh, lg_divide (by positivity) (by positivity),
      lg_mul (by positivity) (by positivity)]
  simp only [lg_pow,lg_two]
  ring

def bill (l t m : ℕ) (G H : ℕ → ℝ) (a : Item) : ℝ :=
  fixedFee l t + lg (maskW (walk a.1 a.2)/maskW a.1) +
    (-lg (G (rank a.2))) + (-lg (H (turns l t a))) + extra m l (rank a.2)

theorem info_le (hm : 600 ≤ m) (hl : m ≤ l) (ht : t ≤ 31000)
    (hG : Prior G) (hH : Prior H) (hD : Decoder l t A (Read.decode l t A))
    {a : Item} (ha : a ∈ live l t A maskLaw) (hx : a.1%3 ≠ 0) :
    Roll.info l t m A maskLaw G H (Read.decode l t A) a ≤
      bill l t m G H a + lg (Read.den A (code l t) a.1 0 a.1 a.2) := by
  obtain ⟨hu,hw,hLen⟩ := live_good maskFair ha
  have hc := card_pos.mpr (show A.Nonempty from ⟨_,hu⟩)
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast hc
  have hw' := maskFlow.product_pos hx hw
  have hy := maskW_pos _ (walk_unit hx hw)
  have hW := maskW_pos _ hx
  have hp : 0 < prob maskLaw a.1 a.2 := (mem_filter.mp ha).2.1
  have hdec := hD.pos a hu ⟨hw,hLen⟩
  have hR : 0 < Roll.refMass l t m G H (Read.decode l t A) a := by
    have hh := hG.pos (rank a.2)
    have hturn := hH.pos (turns l t a)
    unfold Roll.refMass
    positivity
  rw [Roll.info,lg_divide (live_mass ha) hR,lg_reference hG hH hdec,
    QMass,lg_divide hp hA,maskFlow.path hx hw,lg_mul (by positivity) hw'.ne',
    lg_mul (by positivity) (by positivity),lg_pow,bill,fixedFee]
  linarith only [decoder_floor (l:=l) (a:=a) hc hx hw hLen, extra_le (k:=rank a.2) hm hl ht]

theorem joint_bound (hm : 600 ≤ m) (hl : m ≤ l) (ht : t ≤ 31000)
    (hG : Prior G) (hH : Prior H) (hD : Decoder l t A (Read.decode l t A))
    (hx : ∀ x∈A, x%3 ≠ 0) :
    joint maskLaw A t (Roll.info l t m A maskLaw G H (Read.decode l t A)) ≤
      joint maskLaw A t (bill l t m G H) +
      chargeAll A (code l t) t / Real.log 2 := by
  rw [←charge_eq A (code l t) t hx]
  simp only [joint_live maskFair l,← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (info_le hm hl ht hG hH hD ha (hx _ (live_good maskFair ha).1)) (live_mass ha).le

end Tide
#print axioms Tide.info_le
#print axioms Tide.joint_bound
end CollatzLocal.TritCube.Path.Fan
end
end
