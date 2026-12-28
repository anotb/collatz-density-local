module
public import D37RidgeFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open PhysicalProof
namespace Ridge
variable {k : Kernel} (p : k.Rule) {y m : ℕ} {θ : ℝ}

theorem lower_ratio {z : ℝ} (hz : 3^22 ≤ z) : 1.128*Ray.r z ≤ z^(c-1) := by
  have hp : 0<z := lt_of_lt_of_le (by norm_num) hz
  have h : 1.128 ≤ z^(c-c₀) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num : (0:ℝ)≤3^22) hz
      (by norm_num [c,c₀]))
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3)]
    apply power_bottom 11 100 <;> norm_num [c,c₀]
  rw [Ray.r,show c-1=(c-c₀)+(c₀-1) by ring,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem upper_ratio {z : ℝ} (hp : 0<z) (hz : z ≤ 3^23) : z^(c-1) ≤ 1.135*Ray.r z := by
  have h : z^(c-c₀) ≤ 1.135 := by
    refine le_trans (Real.rpow_le_rpow hp.le hz (by norm_num [c,c₀] : 0 ≤ c-c₀)) ?_
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3)]
    apply power_top 23 200 <;> norm_num [c,c₀]
  rw [Ray.r,show c-1=(c-c₀)+(c₀-1) by ring,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem entrance (h : Valid p) (ht : 1≤θ ∧ θ≤3) (hs : 0 < start (sites k) θ y) :
    (collatzAccel y:ℝ)<lowMark θ ∧ Ready θ 0 y ∧ inside θ y ∧
      start (sites k) θ y ≤ cash k 0 0 y := by
  have hn : y<2^144 := by
    by_contra hn
    rw [start,ite_eq_right hn] at hs
    exact (lt_irrefl _ hs).elim
  have hu := k.value_nonneg y (by decide : 0≤11)
  have hc := mul_nonneg hu (correction_nn ht.1 y)
  have hp : 0 ≤ k.value y 0*Ray.r y := mul_nonneg hu (by unfold Ray.r;positivity)
  rw [start,ite_eq_left hn,rawStart,site_mod p h.periods] at hs ⊢
  have hr : 0 < k.value y 0*Ray.signedAt 21 y θ := by linarith only [hc,hs]
  have hv : y%3≠0 := by
    intro he
    rw [Kernel.value,ite_eq_left he,zero_mul] at hr
    exact lt_irrefl _ hr
  have ho : Odd y := by
    by_contra hy
    rw [Ray.signedAt,ite_eq_right hy,mul_zero] at hr
    exact lt_irrefl _ hr
  rw [Ray.signedAt,ite_eq_left ho] at hr
  change 0 < k.value y 0*(Ray.r y*((if lowMark θ ≤ y then 1 else 0) -
    (if lowMark θ ≤ collatzAccel y then 1 else 0))) at hr
  have ha : lowMark θ ≤ y ∧ (collatzAccel y:ℝ)<lowMark θ := by
    split_ifs at hr with h₁ h₂
    · linarith only [hr]
    · exact ⟨h₁,not_le.mp h₂⟩
    · linarith only [hp,hr]
    · linarith only [hr]
  refine ⟨ha.2,.begin hn ha.2 ho hv,⟨ha.1,hn.trans_le tiny_top⟩,?_⟩
  have h₁ := lower_ratio ((lowMark_bounds ht).1.trans ha.1)
  unfold lowMark at ha
  rw [Ray.signedAt,ite_eq_left ho,ite_eq_left ha.1,ite_eq_right ha.2.not_ge,
    sub_zero,mul_one,cash,k.ridge_fund20_zero p,zero,neg_zero,show e 0=1 by simp [e],one_mul]
  linarith only [hc,mul_le_mul_of_nonneg_left h₁ hu]

theorem low_back (h : Valid p) (ht : 1≤θ ∧ θ≤3)
    (ha : Active θ (collatzAccel y)) (hl : Link y) (hy : (y:ℝ)<lowMark θ)
    (m n : ℕ) : start (sites k) θ y + cash k m n y ≤ 0 := by
  have hu := k.value_nonneg y (by decide : 0≤11)
  have hp : 0 < (y:ℝ) := by exact_mod_cast hl.1.pos
  have hh : (y:ℝ)≤3^23 := hy.le.trans (lowMark_bounds ht).2
  have hyt : y<2^144 := by exact_mod_cast (hh.trans_lt (by norm_num : (3:ℝ)^23 < 2^144))
  have hx := ha.2.1.1
  have h₁ : (Ray.D 21 0:ℝ)*θ ≤ y := by
    have h₂ : (collatzAccel y:ℝ)+1 ≤ 2*((y:ℝ)+1) := by exact_mod_cast age_step y hl.1
    have h₃ : (1:ℝ)≤y := by exact_mod_cast (show 1≤y from hl.1.pos)
    unfold lowMark at hx
    linarith only [hx,h₂,h₃]
  unfold lowMark at hy hx
  rw [start,ite_eq_left hyt,rawStart,site_mod p h.periods,Ray.signedAt,ite_eq_left hl.1,
    ite_eq_right hy.not_ge,ite_eq_left hx,correction,ite_eq_left hl.1,Ray.block,
    Nat.cast_ofNat,ite_eq_left h₁,ite_eq_right hy.not_ge]
  have hm := upper_ratio hp hh
  unfold Ray.r at hm ⊢
  linarith only [cash_ceiling p m n y,mul_le_mul_of_nonneg_left hm hu]

def charge (θ : ℝ) (y : ℕ) :=
  (if Root θ y then reward y else 0) + (if Direct θ y then ticket y else 0)

theorem charge_nn (θ : ℝ) (y : ℕ) : 0 ≤ charge θ y := by
  rw [charge]
  exact add_nonneg (by split;exact reward_nn y;exact le_rfl)
    (by split;exact ticket_nn y;exact le_rfl)

theorem high_charge (h : Direct θ y) : ticket y ≤ charge θ y := by
  rw [charge,ite_eq_left h]
  exact le_add_of_nonneg_left (by split;exact reward_nn _;exact le_rfl)

theorem root_charge (h : Root θ y) : reward y ≤ charge θ y := by
  rw [charge,ite_eq_left h]
  exact le_add_of_nonneg_right (by split;exact ticket_nn _;exact le_rfl)

def cost (p : k.Rule) (θ : ℝ) (y : ℕ) :=
  due k θ y+invoice p θ y+charge θ y

theorem cost_parts (ht : 1≤θ) (y : ℕ) :
    0 ≤ cost p θ y ∧ invoice p θ y ≤ cost p θ y ∧ charge θ y ≤ cost p θ y := by
  have a := invoice_nn p ht y
  have b := due_nn p θ y
  have d := charge_nn θ y
  unfold cost
  exact ⟨add_nonneg (add_nonneg b a) d,(le_add_of_nonneg_left b).trans
    (le_add_of_nonneg_right d),le_add_of_nonneg_left (add_nonneg b a)⟩

theorem high (ht : 1≤θ ∧ θ≤3)
    (r : Ready θ m y) (hy : top≤y) (n : ℕ) : cash k m n y ≤ cost p θ y := by
  by_cases hu : (↑(m+1:ℕ):ℝ) ≤ 13130
  · have hp : lowMark θ≤y := (lowMark_bounds ht).2.trans
      (by exact_mod_cast low_top.le.trans hy : (3:ℝ)^23 ≤ y)
    have hh : m+1 ≤ 13130 := by exact_mod_cast hu
    have hb := fast_ge (r.history hp) (by omega) hu (real_high hy)
    refine le_trans ?_ (cost_parts p ht.1 y).2.1
    refine le_trans ?_ (le_add_of_nonneg_right
      (drop_nn (V:=sites k) (fun x => k.value_nonneg x (by decide)) y))
    refine le_trans ?_ (le_add_of_nonneg_right (p.ridge_bill20_nn ht.1 y))
    have h₀ : 0 ≤ k.ridge_lines20 θ y := sum_nonneg fun _ _ =>
      mul_nonneg (e_pos _).le (k.layer_nn _ ht.1 (by decide) _ _)
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg h₀ (short_nn _ _)))
    exact (cash_ceiling p m n y).trans ((mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) y) (c-1))
      (k.value_le y (by decide : 0≤11))).trans hb)
  · have h₁ : Direct θ y := ⟨by rw [r.slot_eq];exact r,hy⟩
    have h₂ : (13130:ℝ) ≤ slot θ y := by
      rw [r.slot_eq]
      have hv : ¬m+1≤13130 := by exact_mod_cast hu
      exact_mod_cast (show 13130≤m by omega)
    have he := direct_paid h₁ h₂
    rw [r.slot_eq] at he
    exact (cash_offer p m n r.odd.pos).trans (he.trans ((high_charge h₁).trans
      (cost_parts p ht.1 y).2.2))

theorem assign (h : Valid p) (ht : 1≤θ ∧ θ≤3)
    (r : Ready θ m y) (hl : lowMark θ≤y) :
    cash k m (left θ (collatzAccel y)) y ≤ cost p θ y := by
  by_cases hh : top≤y
  · exact high p ht r hh _
  by_cases hr : D ≤ β m + g*bits y
  · have ht' : Root θ y := by rw [Root,r.slot_eq];exact ⟨r,⟨hl,not_le.mp hh⟩,hr⟩
    have he := root_paid ht'
    rw [r.slot_eq] at he
    exact (cash_offer p _ _ r.odd.pos).trans (he.trans
      ((root_charge ht').trans (cost_parts p ht.1 y).2.2))
  rcases eq_or_lt_of_le r.date with he|he
  · subst m
    refine (cash_full p _ _ _).trans ?_
    refine le_trans ?_ (cost_parts p ht.1 y).2.1
    refine le_trans ?_ (le_add_of_nonneg_left
      (add_nonneg (k.ridge_baseline_nn ht.1 y) (p.ridge_bill20_nn ht.1 y)))
    have hq : 3^21 ≤ y := by
      exact_mod_cast (show (3:ℝ)^21 ≤ y from (by norm_num : (3:ℝ)^21≤3^22).trans
        ((lowMark_bounds ht).1.trans hl))
    rw [dropped,ite_eq_left ⟨hq,(not_le.mp hr).le⟩,site_mod p h.periods]
  · have ha : Active θ y := by
      rw [Active,r.slot_eq]
      exact ⟨r,⟨hl,not_le.mp hh⟩,he,not_le.mp hr⟩
    rw [cost,due,ite_eq_left ha,r.slot_eq,invoice]
    refine le_trans ?_ (le_add_of_nonneg_right (charge_nn _ _))
    refine le_trans ?_ (add_le_add le_rfl (le_add_of_nonneg_right
      (drop_nn (V:=sites k) (fun x => k.value_nonneg x (by decide)) y)))
    exact p.ridge_tick20 h.periods h.level h.discount ht.1 (r.history hl)
      (not_le.mp hh) (r.parent ht) he (not_le.mp hr).le

theorem budget (h : Valid p) (ht : 1≤θ ∧ θ≤3) (y : ℕ) :
    start (sites k) θ y + inflow k θ y ≤ cost p θ y := by
  by_cases hs : 0 < start (sites k) θ y
  · obtain ⟨hx,hr,hi,he⟩ := entrance p h ht hs
    have hn : ¬(Active θ (collatzAccel y) ∧ Link y) :=
      fun ha => (not_lt_of_ge ha.1.2.1.1) hx
    have hl : left θ (collatzAccel y)=0 := by
      have hu := (horizon_test ht.1 (hr.parent ht) (j:=1) (by decide)).not.mpr
        (not_le.mpr (show (collatzAccel y:ℝ)<coord θ 1 by rw [coord_one];exact hx))
      unfold left
      omega
    rw [inflow,ite_eq_right hn,add_zero]
    refine he.trans ?_
    have hh := assign p h ht hr hi.1
    rwa [hl] at hh
  · rw [inflow]
    split
    · rename_i hy
      by_cases hl : lowMark θ≤y
      · have hr := Ready.edge hy.1.1 hy.1.2 hy.2
        exact (add_le_of_nonpos_left (not_lt.mp hs)).trans (assign p h ht hr hl)
      · exact (low_back p h ht hy.1 hy.2 (not_le.mp hl) _ _).trans (cost_parts p ht.1 y).1
    · rw [add_zero]
      exact (not_lt.mp hs).trans (cost_parts p ht.1 y).1

theorem balance (h : Valid p) (ht : 1≤θ ∧ θ≤3) :
    ∑ y ∈ range roof, start (sites k) θ y ≤
      (∑ y ∈ range roof, invoice p θ y) +
      ((∑ x ∈ roots θ, reward x) + ∑ y ∈ direct θ, ticket y) := by
  have hb := sum_le_sum (s:=range roof) fun y _ => budget p h ht y
  simp only [cost,charge,sum_add_distrib] at hb
  rw [roots,direct,sum_filter,sum_filter]
  linarith only [hb,current p h ht.1]

def Routed : Prop := ∀ θ : ℝ, 1≤θ ∧ θ≤3 →
      (∑ x ∈ roots θ, reward x) + (∑ y ∈ direct θ, ticket y) ≤ ∑ y ∈ sources, ticket y

theorem production (t : Table) (v : Duration.Profile) (f : Routed) :
    0.000342 ≤ ∑ y ∈ sources, ticket y := by
  obtain ⟨g⟩ := Ray.catalog_exists 9002 14234
  obtain ⟨k,p,h,hμ⟩ := t
  have hp := positive p g v h.periods h.level h.discount hμ
  have hb := hp.trans (g.law.mono (g:=fun i =>
      (∑ y ∈ range roof, invoice p (g.cut i) y) + (∑ y ∈ sources, ticket y))
    (fun i hi => (balance p h (g.support i hi)).trans
      (add_le_add le_rfl (f _ (g.support i hi)))))
  rw [g.law.add,g.law.const] at hb
  linarith only [hb]

#print axioms entrance
#print axioms low_back
#print axioms budget
#print axioms production
end Ridge

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
