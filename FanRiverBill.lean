module
public import FanRiverCost
public import FanRiverStrip
public import D37SourcePhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Source Source.Contact
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {k : Kernel} {p : k.Rule} {T M X : ℕ}

def scale := ((3^23:ℕ):ℝ)^deficit

theorem scale_lower : 6 ≤ scale := by
  unfold scale deficit
  apply power_bottom 37 500 <;> norm_num

theorem band_scale (h : Law p) (j : ℕ) :
    (band j:ℝ)^deficit ≤ scale * e (p.s*(j+1:ℕ)) := by
  have h₃ : (3:ℝ) ≤ e 1.585 := by
    unfold e
    apply power_bottom 317 200 <;> norm_num
  have hc : 0 < deficit := by norm_num [deficit]
  have h₀ : (3:ℝ)^j ≤ e (1.585*j) := by
    rw [e,Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    exact pow_le_pow_left₀ (by norm_num) h₃ _
  rw [band,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),show ((3^j:ℕ):ℝ)=(3:ℝ)^j by push_cast; rfl]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Real.rpow_le_rpow (by positivity) h₀ hc.le).trans ?_
  rw [show (e (1.585*j))^deficit = e (1.585*j*deficit) from
    (Real.rpow_mul (by norm_num : (0:ℝ)≤2) _ _).symm]
  apply e_mono
  rw [Kernel.Rule.s,h.level,h.slope]
  push_cast
  unfold speed deficit
  linarith only

theorem increment_cost (h : Law p) (T j : ℕ) :
    (∑ y ∈ range (roofAt T), if marked j y then rate y*k.drop j y 0 else 0)
      ≤ 4100/3807*scale*(e (p.s*(j+1:ℕ))*p.δ j 0) := by
  have hq : Odd (p.stride (j+1)) := by
    rw [Kernel.Rule.stride,h.period]
    exact ((by decide : Odd (3:ℕ)).pow).mul ((by decide : Odd (3:ℕ)).pow)
  have hl : band j = 81*p.stride (j+1) := by
    rw [band,Kernel.Rule.stride,h.period,pow_succ]
    ring
  have hp (y : ℕ) : k.drop j (y+p.stride (j+1)) 0 = k.drop j y 0 := by
    simpa only [mul_one] using p.period_drop j y 0 1 (by decide)
  rw [← sum_filter]
  refine (stripIncrement hq hl (fun y => k.drop j y 0) hp
    (fun y => (k.drop_bounds j y (by decide)).1) ((range (roofAt T)).filter (marked j))
    (fun y hy => show marked j y from (mem_filter.mp hy).2)).trans ?_
  change 4100/3807*(band j:ℝ)^deficit*p.δ j 0 ≤ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (band_scale h j)
    (by norm_num : (0:ℝ)≤4100/3807)) (p.δ_nn j (by decide : 0≤11))).trans_eq ?_
  ring

theorem all_costs (h : Law p) (T : ℕ) :
    (∑ y ∈ range (roofAt T), toll k T y) ≤ 4100/3807*scale*(p.μ 0/17) := by
  unfold toll
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => increment_cost h T j)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (p.record_bound _ (by decide))
    (by unfold scale; positivity)

theorem repeated (h : Law p) (x : ℕ) : k.value (x+3^18) 0 = k.value x 0 := by
  simpa only [mul_one,h.period] using p.periodic x 0 1 (by decide)

theorem gross (h : Law p) (ht : 500≤T) :
    157447/760320*scale*p.μ 0 ≤ ∑ y ∈ range (roofAt T), entry k T y := by
  rw [Kernel.Rule.μ,Kernel.avg,h.period]
  unfold entry
  rw [← sum_filter]
  refine stripOpening (fun y => k.value y 0) (repeated h)
    (fun y => k.value_nonneg y (by decide)) ?_ _ ?_
  · intro y hy
    simp [Kernel.value,hy]
  · intro y ho hu hl he hh
    exact mem_filter.mpr ⟨mem_range.mpr (hh.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega : 500≤T+41))),Arrive.start ho hu hl he hh⟩

theorem returns (h : Law p) (T : ℕ) :
    (∑ y ∈ range (roofAt T), refund k y) ≤ 7/54*scale*p.μ 0 := by
  rw [Kernel.Rule.μ,Kernel.avg,h.period]
  unfold refund
  rw [← sum_filter]
  exact stripNegative (fun y => k.value y 0) (repeated h)
    (fun y => k.value_nonneg y (by decide)) _ (fun _ hy => (mem_filter.mp hy).2)

theorem low_cost (T : ℕ) (hx : 20+deficit*X ≤ speed*M) :
    (∑ y ∈ range (roofAt T), discardAt M X y) ≤ 14/2^20 := by
  have hc : 0 < deficit := by norm_num [deficit]
  have hp : (e (X:ℝ))^deficit = e (X*deficit) :=
    (Real.rpow_mul (by norm_num : (0:ℝ)≤2) _ _).symm
  let S := (range (roofAt T)).filter (fun y => 0<y ∧ y<2^X)
  have hs (y : ℕ) (hy : y ∈ S) : 0<y ∧ (y:ℝ) ≤ e X := by
    rw [e_nat]
    exact ⟨(mem_filter.mp hy).2.1,by exact_mod_cast (mem_filter.mp hy).2.2.le⟩
  have hr : (∑ y ∈ S, rate y) ≤ e (X*deficit)/deficit := by
    refine le_trans (b:=∑ y ∈ S, (y:ℝ)^deficit/y) ?_ ?_
    · apply sum_le_sum
      intro y hy
      have hy₀ : 0<(y:ℝ) := by exact_mod_cast (hs y hy).1
      rw [rate,show -exponent=deficit-1 by norm_num [exponent,deficit],
        Real.rpow_sub_one hy₀.ne']
    · rw [← hp]
      exact shell_sum hc (by norm_num [deficit]) (e_pos _).le hs
  unfold discardAt
  rw [← sum_filter,← mul_sum]
  refine (mul_le_mul_of_nonneg_left hr (wave_bounds M).1).trans ?_
  rw [wave,← mul_div_assoc,← e_add]
  have he := e_down 20 (show -(speed*M)+X*deficit ≤ -(↑(20:ℕ):ℝ) by
    push_cast
    linarith only [hx])
  exact (div_le_div_of_nonneg_right he hc.le).trans (by norm_num [deficit])

theorem retained (h : Law p) (ht : 500≤T) (hx : 20+deficit*X ≤ speed*M) :
    1/(2:ℝ)^13 + 1/2^35 ≤ (∑ y ∈ range (roofAt T), rootPrice T M X y) +
      ∑ y ∈ range (roofAt T), topPrice T M y := by
  have hl := mul_le_mul scale_lower h.mean (by norm_num) (by unfold scale; positivity)
  linarith only [net h T M X,gross h ht,returns h T,all_costs h T,low_cost T hx,hl]

#print axioms retained
end
end CollatzLocal.Narrow.DensityRoute.Port.River
end
