module
public import D37DeltaBloomTail
public import D37DeltaWinterRiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the first arrival at its own date and sum with the
exact binomial tails of all thirty-three tests. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Pulse
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LowProof
open Frost (c β)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem dated_fee {t h s H m k : ℕ} {S : Finset ℕ}
    (hA : (rich h s).card*2^k ≤ 2^s) (hm : c*H+(24+t:ℕ) ≤ β m+k)
    (hs : ∀ x ∈ S, x < 2^H ∧ Funded h s x) :
    (∑ x ∈ S, e (-β m)*(x:ℝ)^(c-1)) ≤ 20/2^(24+t) := by
  have hc : 0<c := by norm_num [c]
  have hv : ((rich h s).card:ℝ)*(2:ℝ)^k ≤ 2^s := by exact_mod_cast hA
  have hq' : ((rich h s).card:ℝ)/2^s ≤ ((2:ℝ)^k)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hv
  have he : e (-β m)*((2:ℝ)^H)^c*((2:ℝ)^k)⁻¹ ≤ ((2:ℝ)^(24+t))⁻¹ := by
    have hw : ((2:ℝ)^H)^c = e ((H:ℝ)*c) := by
      rw [← e_nat,e,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      rfl
    rw [hw,← e_nat k,← e_neg,← e_add,← e_add]
    apply e_down (24+t)
    linarith only [hm]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (stopping_sum hs) (e_pos _).le).trans ?_
  calc
    _ = e (-β m)*((2:ℝ)^H)^c*(((rich h s).card:ℝ)/2^s)/c := by ring
    _ ≤ ((2:ℝ)^(24+t))⁻¹/c := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hq' (mul_nonneg (e_pos _).le (by positivity))).trans he) hc.le
    _ ≤ _ := by
      rw [div_eq_mul_inv, mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by norm_num [c]) (by positivity)

#print axioms dated_fee
end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Pulse
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LowProof
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
open PhysicalProof
namespace Brook
theorem fee (j : Fin 33) :
    (∑ x ∈ range roof, penalty (row j) x) ≤ 20/(2:ℝ)^(24+bonus j) := by
  unfold penalty
  rw [← sum_filter]
  apply Pulse.dated_fee (thin j) _ (fun x hx => (mem_filter.mp hx).2)
  have h := margins j
  dsimp only at h
  push_cast
  linarith only [h]

theorem lost :
    (∑ x ∈ range roof, loss x) ≤ 411/10^8 := by
  have eq : (∑ j : Fin 33, 20/(2:ℚ)^(24+bonus j)) ≤ 411/10^8 := by decide +kernel
  unfold loss
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => fee j)).trans ?_
  have hh := (Rat.cast_le (K:=ℝ)).mpr eq
  push_cast at hh
  exact hh
#print axioms lost
end Brook

namespace Frost
def exactFee (μ : ℝ) := stripRate*e (178*κ)*(μ/17) + 1/10^9 +
    8980 * (stripRate * μ / (44*2^12)) + 411/10^8

theorem exact_bill (μ : ℝ) (hμ : 0.000900 ≤ μ) :
    0.0002195 + exactFee μ ≤ openingGain μ := by
  have he : e (178*κ) ≤ 1.327 := by
    unfold e
    apply power_top 51 125 <;> norm_num [κ]
  have hd : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  have hn : 0 ≤ μ := le_trans (by norm_num) hμ
  have hp := mul_nonneg hn base_nn
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul he (sub_le_sub_right d₀_bounds.2 1) hd (by norm_num)) hp
  have h₂ := mul_le_mul_of_nonneg_left d₀_bounds.1 hp
  have h₃ := mul_le_mul_of_nonneg_left first_bounds.2.2.2.1 hp
  have h₄ := mul_le_mul_of_nonneg_left d₀_bounds.2 hp
  have h₅ := mul_le_mul_of_nonneg_left base_low hn
  unfold exactFee stripRate openingGain
  linarith only [h₁,h₂,h₃,h₄,h₅,hμ,shift_small]

#print axioms exact_bill
end Frost

open Frost (c β α κ g D sites mean_eq short_nn short_bound exactFee exact_bill start start_bound)
namespace River
variable {k : Kernel} (p : k.Rule)
theorem exact_accounts (G : Grid) (v : Duration.Profile) (hm : p.fits) (ha : p.α=α)
    (hk : k.κ=κ) :
    G.law.avg (fun i => ∑ x ∈ range roof, invoice p (G.cut i) x) ≤ exactFee (p.μ 0) := by
  have h₁ := G.law.uniform _ _ (fun i hi => short_bound v (G.support i hi))
  have h₂ := Brook.lost
  rw [G.law.add] at h₁
  simp only [invoice,Kernel.ice_baseline,sum_add_distrib]
  rw [G.law.add,G.law.add,G.law.add,G.law.add,G.law.const]
  unfold exactFee
  linarith only [p.ice_price_lines G hm ha hk,p.ice_price20 G hm,h₁,h₂]

theorem surplus (G : Grid) (v : Duration.Profile) (hm : p.fits) (ha : p.α=α)
    (hk : k.κ=κ) (hμ : 0.000900 ≤ p.μ 0) :
    0.0002195 + G.law.avg (fun i => ∑ x ∈ range roof, invoice p (G.cut i) x) ≤
      G.law.avg (fun i => ∑ x ∈ range roof, start (sites k) (G.cut i) x) := by
  refine (add_le_add le_rfl (exact_accounts p G v hm ha hk)).trans ((exact_bill _ hμ).trans ?_)
  rw [← mean_eq p hm]
  exact start_bound G _ (fun x => k.value_nonneg x (by decide)) (fun x => k.value_le x (by decide))

theorem bounty (t : Table) (v : Duration.Profile) (f : Routed) :
    0.0002195 ≤ ∑ y ∈ sources, ticket y := by
  obtain ⟨g⟩ := Ray.catalog_exists 9002 14234
  obtain ⟨k,p,h,hμ⟩ := t
  have hp := surplus p g v h.periods h.level h.discount hμ
  have hb := hp.trans (g.law.mono (g:=fun i =>
      (∑ y ∈ range roof, invoice p (g.cut i) y) + (∑ y ∈ sources, ticket y))
    (fun i hi => (balance p h (g.support i hi)).trans
      (add_le_add le_rfl (f _ (g.support i hi)))))
  rw [g.law.add,g.law.const] at hb
  linarith only [hb]

#print axioms bounty
end River
end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
