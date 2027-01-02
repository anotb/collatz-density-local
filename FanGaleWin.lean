module
public import FanGalePrior
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Reprice the clock using the final weight of the walk and the new turn prior. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Gale
open Forecast
theorem spin_bill {x t m l : ℕ} {P E : ℝ} {G : ℕ → ℝ}
    (hr : x%243=146) (hl : 2^t ≤ 2*3^l)
    (hv : fixedFee l t ≤ -1.5)
    (hw : mean maskLaw x t (fun w => lg (maskW (walk x w)/maskW x)) ≤ 0.19)
    (hp : mean maskLaw x t (fun w => -lg (G (rank w))) ≤ P)
    (he : topRank t ≤ E * (329/320:ℝ)^(l-m)) :
    mean maskLaw x t (fun w => Tide.bill l t m G spin (x,w)) ≤ 4.296 + P + 24*E := by
  have hd := spin_le hr hl
  have hrank := (mask_rank_exact x t (mask146_unit hr)).trans he
  have hu : mean maskLaw x t (fun w => extra m l (rank w)) ≤ 24*E := by
    have hb : ∀ k, extra m l k = (24/(329/320:ℝ)^(l-m))*(329/320:ℝ)^k := by
      intro k
      unfold extra
      ring
    simp only [hb,expected_mul]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left hrank (by norm_num)
  simp only [Tide.bill,expected_add,expected_const maskFair]
  linarith only [hv,hw,hp,hd,hu]


variable {A B : Finset ℕ} {t l : ℕ}

private theorem size_bill (D dA : ℕ)
    (hz : 486 * 2^t * 2^dA ≤ 2^D * 2 * 3^l)
    (hA : A.Nonempty) (hh : 1/2^dA < 162*density l A) :
    (t:ℝ)-lg A.card ≤ (D:ℝ) := by
  have hz' : 486 * (2:ℝ)^t * 2^dA ≤ 2^D * 2 * 3^l := by exact_mod_cast hz
  rw [density,←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)] at hh
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
  have hu : (2:ℝ)^t ≤ 2^D * A.card := by
    apply le_of_mul_le_mul_right _ (show 0 < 486*(2:ℝ)^dA by positivity)
    have hc := mul_le_mul_of_nonneg_left hh.le (show 0 ≤ 2*(2:ℝ)^D by positivity)
    linarith only [hz',hc]
  have hr : lg (2^t) ≤ lg (2^D * A.card) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hu)
      (Real.log_nonneg (by norm_num))
  rw [lg_mul (by positivity) ha.ne',lg_pow,lg_pow,lg_two] at hr
  linarith only [hr]

theorem win (m l t k F dA dB D : ℕ) (P E C U : ℝ)
    (hw : ∀ x : ℕ, x%243=146 → mean maskLaw x t (fun w => lg (maskW (walk x w)/maskW x)) ≤ 0.19)
    (hm : 600 ≤ m) (hl : m ≤ l) (ht : t ≤ 31000)
    (htl : 3^l ≤ 2^t) (htu : 2^t ≤ 2*3^l)
    (hv : 2^5 * 3^(2*l) ≤ 3^2*2^(2*t))
    (he : topRank t ≤ E * (329/320:ℝ)^(l-m))
    (hf : 59*t+540*140 ≤ 540*F)
    (hk : topRank t ≤ (5/10000:ℝ)*(329/320:ℝ)^(k+1))
    (prior : ∃ G : ℕ → ℝ, Prior G ∧ ∀ x : ℕ, x%3 ≠ 0 →
      mean maskLaw x t (fun w => -lg (G (rank w))) ≤ P)
    (hz : 486 * 2^t * 2^dA ≤ 2^D * 2 * 3^l)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (budget : Budget l t C U)
    (slack : 4.296 + P + 24*E + (C*D + U/0.693) <
      (dB:ℝ) - ((dB:ℝ)+7)*0.00173 - 3/(256*0.693))
    (hB : density m B ≤ 1/2^dB) (A : Finset ℕ)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%243=146)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (hh : 1/2^dA < 162*density l A) :
    ∃ x ∈ A, 1/2^F < gain x t m k B := by
  by_contra! hno
  obtain ⟨G,hG,hprior⟩ := prior
  have hu (x) (ha : x ∈ A) := mask146_unit (hx x ha)
  have hd := Read.decoder l t A hu inj
  have small : joint maskLaw A t (miss m B) ≤ 0.00173 :=
    joint_le hA fun x ha => loss_le (hu x ha) hf hk (hno x ha)
  have low := Roll.lower maskFair hA hG spin_valid hd dB
    (m:=m) ((le_div_iff₀ (by positivity)).mp hB) small
  have mid := joint_bound hm hl ht hG spin_valid hd hu
  have high : joint maskLaw A t (Tide.bill l t m G spin) ≤ 4.296 + P + 24*E :=
    joint_le hA fun x ha => spin_bill (hx x ha) htu (volume l t hv) (hw x (hx x ha)) (hprior x (hu x ha)) he
  have hz' := mul_le_mul_of_nonneg_left (size_bill D dA hz hA hh) hC
  have hlog : 0.693 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hs := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 3 by norm_num)
    (show (0:ℝ) < 256*0.693 by norm_num)
    (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 256))
  have hpay := budget A hA hx inj
  have hr : ∀ x∈A, code l t x < 2^t := fun x _ =>
    (Nat.mod_lt (2^t*x) (by positivity : 0 < 3^l)).trans_le htl
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [Forecast.bits_sum hA inj hr,←mul_assoc] at hpay
  have paid := div_le_div_of_nonneg_right hpay hp.le
  rw [add_div,mul_div_cancel_right₀ _ hp.ne'] at paid
  have hc := div_le_div_of_nonneg_left hU (by norm_num : (0:ℝ)<0.693) hlog
  linarith only [hs,hc,paid,hz',slack,low,mid,high]


end Gale

end Tide
#print axioms Tide.Gale.spin_bill
#print axioms Tide.Gale.win
end CollatzLocal.TritCube.Path.Fan
end
end
