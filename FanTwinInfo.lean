module
public import FanTwinSum
public import FanTwinBounds
import all FanTideInfo
import all FanTideExtra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The same tail price also covers the omitted boost on high-rank paths.
In the remaining paths the decoder pays the full two-bit rebate. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
set_option exponentiation.threshold 200000

variable {A : Finset ℕ} {l t m : ℕ} {G H : ℕ → ℝ}

private theorem extra_four {k : ℕ} (hm : 600 ≤ m) (hl : m ≤ l) (ht : t ≤ 31000) :
    ((k+m-l:ℕ):ℝ)*lg 3 + (if k+5 ≤ l then 0 else (4:ℝ)*t) ≤ extra m l k := by
  by_cases hc : k+5 ≤ l
  · simpa only [ite_eq_left hc] using extra_le (k:=k) hm hl ht
  rw [ite_eq_right hc,show extra m l k = 24*(329/320:ℝ)^(k+m-l) by
    rw [extra,div_eq_iff (by positivity),mul_assoc,←pow_add,show k+m-l+(l-m)=k by omega]]
  have hp := mul_le_mul_of_nonneg_left Cash.lg3_cost (Nat.cast_nonneg (α:=ℝ) (k+m-l))
  have hr := ramp (k+m-l)
  have ht' : (t:ℝ) ≤ 31000 := by exact_mod_cast ht
  have high : (124000:ℝ) ≤ (329/320:ℝ)^(k+m-l) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 329/320) (by omega : 500 ≤ k+m-l))
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel : (124000:ℕ)*320^500 ≤ 329^500)
  linarith only [hp,hr,ht',high]

private theorem decode_floor {a : Item} (ha : 0 < A.card)
    (hx : a.1%3 ≠ 0) (hw : good a.1 a.2) (ht : a.2.length=t)
    (hd : 0 < decode l t A a) :
    (t:ℝ) - lg A.card + lg (edgeProduct maskP a.1 a.2) -
      lg (Read.den A (code l t) a.1 0 a.1 a.2) +
      lg (boost A (code l t) a.1 0 0 0 a.1 a.2) -
      (if rank a.2+5 ≤ l then 0 else (4:ℝ)*t) ≤ lg (decode l t A a) := by
  have base := decoder_floor (l:=l) (a:=a) ha hx hw ht
  have hb := boost_pos A (code l t) a.1 0 0 0 hx hw
  by_cases hc : rank a.2+5 ≤ l
  · rw [decode,ite_eq_left hc] at hd
    rw [ite_eq_left hc,decode,ite_eq_left hc,lg_mul (pos_of_mul_pos_left hd hb.le).ne' hb.ne']
    rw [ite_eq_left hc] at base
    linarith only [base]
  · have hb' := Cash.lg_le hb (boost_le A (code l t) a.1 0 0 0 hx hw)
    rw [ht,lg_pow,lg_two] at hb'
    rw [ite_eq_right hc,decode,ite_eq_right hc,mul_one]
    rw [ite_eq_right hc] at base
    linarith only [base,hb']

theorem info_le (hm : 600 ≤ m) (hl : m ≤ l) (ht : t ≤ 31000)
    (hG : Prior G) (hH : Prior H) (hD : Decoder l t A (decode l t A))
    {a : Item} (ha : a ∈ live l t A maskLaw) (hx : a.1%3 ≠ 0) :
    Roll.info l t m A maskLaw G H (decode l t A) a ≤
      bill l t m G H a + lg (Read.den A (code l t) a.1 0 a.1 a.2) -
      lg (boost A (code l t) a.1 0 0 0 a.1 a.2) := by
  obtain ⟨hu,hw,hLen⟩ := live_good maskFair ha
  have hc := card_pos.mpr (show A.Nonempty from ⟨_,hu⟩)
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast hc
  have hw' := maskFlow.product_pos hx hw
  have hy := maskW_pos _ (walk_unit hx hw)
  have hW := maskW_pos _ hx
  have hp : 0 < prob maskLaw a.1 a.2 := (mem_filter.mp ha).2.1
  have hdec := hD.pos a hu ⟨hw,hLen⟩
  have hR : 0 < Roll.refMass l t m G H (decode l t A) a := by
    have hh := hG.pos (rank a.2)
    have hturn := hH.pos (turns l t a)
    unfold Roll.refMass
    positivity
  rw [Roll.info,lg_divide (live_mass ha) hR,lg_reference hG hH hdec,
    QMass,lg_divide hp hA,maskFlow.path hx hw,lg_mul (by positivity) hw'.ne',
    lg_mul (by positivity) (by positivity),lg_pow,bill,fixedFee]
  linarith only [decode_floor (a:=a) hc hx hw hLen hdec,extra_four (k:=rank a.2) hm hl ht]

theorem joint_bound (hm : 600 ≤ m) (hl : m ≤ l) (ht : t ≤ 31000)
    (hG : Prior G) (hH : Prior H) (hD : Decoder l t A (decode l t A))
    (hx : ∀ x∈A, x%3 ≠ 0) :
    joint maskLaw A t (Roll.info l t m A maskLaw G H (decode l t A)) ≤
      joint maskLaw A t (bill l t m G H) +
      paidAll A (code l t) t / Real.log 2 := by
  have pos : ∀ x ∈ A, PositiveAlong A (code l t) x := by
    intro x _ j k y w hy hw
    exact boost_pos A (code l t) x 0 j k hy hw
  rw [← paid_eq A (code l t) t hx pos,← add_sub_assoc]
  simp only [joint_live maskFair l,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← mul_add,← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (info_le hm hl ht hG hH hD ha (hx _ (live_good maskFair ha).1)) (live_mass ha).le

#print axioms info_le
#print axioms joint_bound
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
