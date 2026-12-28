module
public import D37RelayStep
public import D37RidgeSmall
public import D37RidgeRay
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
namespace Kernel
variable (k : Kernel)

def ridge_limit20 (m : ℕ) := e (k.κ*m-Ridge.β m)
def ridge_fund20 (m n x : ℕ) :=
  e (-(k.κ*m))*k.flex k.ridge_limit20 (n+1) m x 0 (k.ridge_limit20 m)

theorem ridge_limit20_pos (m : ℕ) : 0 < k.ridge_limit20 m := e_pos _

theorem ridge_fund20_cap (p : k.Rule) (m n x : ℕ) :
    0 ≤ k.ridge_fund20 m n x ∧ k.ridge_fund20 m n x ≤ e (-Ridge.β m)*k.value x 0 := by
  have h := p.flex_cap k.ridge_limit20 k.ridge_limit20_pos (n+1) m x (by decide : 0≤11) (k.ridge_limit20_pos m).le
  refine ⟨mul_nonneg (e_pos _).le h.1, (mul_le_mul_of_nonneg_left h.2 (e_pos _).le).trans_eq ?_⟩
  rw [mul_comm (k.value x 0),← mul_assoc,ridge_limit20,← e_add]
  ring_nf

theorem ridge_fund20_zero (p : k.Rule) (m x : ℕ) :
    k.ridge_fund20 m 0 x = e (-Ridge.β m)*k.value x 0 := by
  rw [ridge_fund20,p.flex_one k.ridge_limit20 m x (by decide : 0≤11),min_self,
    mul_comm (k.value x 0),← mul_assoc,ridge_limit20,← e_add]
  ring_nf

theorem ridge_fund20_anti (p : k.Rule) (m x : ℕ) : Antitone (fun n => k.ridge_fund20 m n x) :=
  antitone_nat_of_succ_le fun j => mul_le_mul_of_nonneg_left
    (k.flex_time p k.ridge_limit20 k.ridge_limit20_pos (j+1) m x (by decide) (k.ridge_limit20_pos m).le)
    (e_pos _).le


def ridge_late20 (j : ℕ) := e (178*Ridge.κ-1.48*Ridge.κ*(j+1:ℕ))
def ridge_lines20 (θ : ℝ) (x : ℕ) :=
  ∑ j ∈ range 8980, ridge_late20 j*k.layer 0 j Ridge.c θ x

def ridge_baseline (θ : ℝ) (x : ℕ) := k.ridge_lines20 θ x + Ridge.short θ x + Ridge.escaped θ x

theorem ridge_baseline_nn {θ : ℝ} (ht : 1 ≤ θ) (x : ℕ) : 0 ≤ k.ridge_baseline θ x :=
  add_nonneg (add_nonneg (sum_nonneg fun j _ =>
    mul_nonneg (e_pos _).le (k.layer_nn _ ht (by decide) _ _)) (Ridge.short_nn _ _))
    (Ridge.fast_nn _ _ _ _)

namespace Rule
variable {k : Kernel} (p : Rule k)

def ridge_scale20 (j : ℕ) := e (-(1.585*Ridge.c)*(j+1:ℕ)-20)/44
def ridge_marked20 (j : ℕ) (θ : ℝ) (x : ℕ) := ridge_scale20 j *
    (p.weighted (j+1) (x%3^(depth j))*Ray.stripAt (depth j) 14233 x Ridge.c θ)
def ridge_bill20 (θ : ℝ) (x : ℕ) := ∑ j ∈ range 8980, p.ridge_marked20 j θ x

theorem ridge_scale20_nn (j : ℕ) : 0 ≤ ridge_scale20 j := div_nonneg (e_pos _).le (by norm_num)
theorem ridge_marked20_nn (j : ℕ) {θ : ℝ} (ht : 1≤θ) (x : ℕ) : 0 ≤ p.ridge_marked20 j θ x :=
  mul_nonneg (ridge_scale20_nn j) (mul_nonneg (p.weighted_nn _ _)
    (Ray.strip_nn _ _ _ (zero_le_one.trans ht)))
theorem ridge_bill20_nn {θ : ℝ} (ht : 1≤θ) (x : ℕ) : 0 ≤ p.ridge_bill20 θ x :=
  sum_nonneg fun _ _ => p.ridge_marked20_nn _ ht x

private theorem ridge_e_pow20 (a : ℝ) (n : ℕ) : e a^n = e (a*n) :=
  (Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2) a n).symm

theorem ridge_carry20 (m n : ℕ) :
    e (-(k.κ*m)) * k.ridge_limit20 m^17 / (p.growth^n * k.ridge_limit20 (m+n)^16) =
    e (16*Ridge.β (m+n)-17*Ridge.β m-16*p.α*n) := by
  rw [ridge_limit20,ridge_limit20,growth,s,ridge_e_pow20,ridge_e_pow20,ridge_e_pow20,← e_add,← e_add,div_eq_mul_inv,
    ← e_neg,← e_add]
  congr 1
  push_cast
  ring

theorem ridge_margin20 (ha : p.α=Ridge.α) (m n x : ℕ) :
    k.ridge_fund20 m n x - k.ridge_fund20 m (n+1) x ≤
      e (16*Ridge.β (m+(n+1))-17*Ridge.β m-16*Ridge.α*(n+1:ℕ)) / 44 * p.weighted (n+1) x := by
  rw [ridge_fund20,ridge_fund20,← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (p.flex_loss k.ridge_limit20 k.ridge_limit20_pos (n+1) m x (by decide) (k.ridge_limit20_pos m).le)
    (e_pos _).le).trans_eq ?_
  rw [← ha,← p.ridge_carry20,weighted]
  ring

theorem ridge_increment20 (ha : p.α=Ridge.α) (hk : k.κ=Ridge.κ) (m j x : ℕ)
    (hh : Ridge.β m + Ridge.g * (1.58496*(21+(j+1:ℕ))) ≤ Ridge.D) :
    k.ridge_fund20 m j x - k.ridge_fund20 m (j+1) x ≤
      e (-(k.κ*m))*k.drop j x 0 + ridge_scale20 j * p.weighted (j+1) x := by
  rcases Ridge.split hh with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (ridge_scale20_nn j) (p.weighted_nn (j+1) x)))
    have hw (i : ℕ) (hi : i ≤ m+(j+1)) : k.ridge_limit20 i=1 := by
      rw [ridge_limit20,h i hi,hk,sub_self,e,Real.rpow_zero]
    rw [ridge_fund20,ridge_fund20,p.flex_flat k.ridge_limit20 j m x (by decide : 0≤11) (fun i _ hi =>
      hw i (by omega)),p.flex_flat k.ridge_limit20 (j+1) m x (by decide : 0≤11)
      (fun i _ hi => hw i hi),hw m (by omega),← mul_sub]
    exact le_rfl
  · refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (e_pos _).le (k.drop_bounds j x (by decide : 0≤11)).1))
    refine (p.ridge_margin20 ha m j x).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (e_mono ?_) (by norm_num)) (p.weighted_nn _ _))
    unfold Ridge.c
    linarith only [h]


def ridge_insert20 (j : ℕ) (θ : ℝ) (y : ℕ) :=
  ridge_late20 j*k.layer 0 j Ridge.c θ y +
  Ridge.fast θ (1.58496*(21+(j+1:ℕ))) (1.48*(j+1:ℕ)-177) y + p.ridge_marked20 j θ y

theorem ridge_insert20_nn (j : ℕ) {θ : ℝ} (ht : 1≤θ) (y : ℕ) : 0 ≤ p.ridge_insert20 j θ y :=
  add_nonneg (add_nonneg (mul_nonneg (e_pos _).le (k.layer_nn _ ht (by decide) _ _))
    (Ridge.fast_nn _ _ _ _)) (p.ridge_marked20_nn j ht y)

variable {θ : ℝ} {m j y : ℕ}

theorem ridge_price20_at (hm : p.fits) (ha : p.α=Ridge.α) (hk : k.κ=Ridge.κ)
    (ht : 1 ≤ θ) (h : backLow θ (m+1) y) (hy : y < top)
    (_hn : m < Ridge.M)
    (hl : Ridge.β m + Ridge.g * bits y ≤ Ridge.D)
    (hinc : Ray.Incident (depth j) y θ) :
    (y:ℝ)^(Ridge.c-1)*(k.ridge_fund20 m j y-k.ridge_fund20 m (j+1) y) ≤ p.ridge_insert20 j θ y := by
  have hy' : 0 < y := h.1.pos
  have hu := trit_height θ ht j y hinc
  have ht' : 1.58496*(21+(j+1:ℕ)) ≤ bits y := by
    by_contra! hh
    have he : e (bits y) < e (1.58496*(21+(j+1:ℕ))) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hh
    rw [e_bits hy'] at he
    exact (not_lt_of_ge hu) he
  have hr := (add_le_add_right (mul_le_mul_of_nonneg_left ht'
    (by norm_num [Ridge.g] : 0 ≤ Ridge.g)) (Ridge.β m)).trans hl
  refine (mul_le_mul_of_nonneg_left (p.ridge_increment20 ha hk m j y hr) (by positivity)).trans ?_
  rw [mul_add,ridge_insert20,ridge_marked20,p.weight_at hm,Ray.charge_strip hy ht hinc]
  refine add_le_add ?_ (le_of_eq (by ring))
  by_cases hd : (↑(m+1:ℕ):ℝ) ≤ 1.48*(j+1:ℕ)-177
  · have hn' : m+1 < 135920 := by
      have hb : bits y < 14233 := by exact_mod_cast bits_lt hy' hy
      have hf : (↑(m+1:ℕ):ℝ) < 135920 := by linarith only [hd,ht',hb]
      exact_mod_cast hf
    refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (e_pos _).le (k.layer_nn Ridge.c ht (by decide : 0≤11) j y)))
    refine le_trans ?_ (Ridge.fast_ge h hn' hd hu)
    have he : e (-(k.κ*m)) ≤ 1 := by
      rw [hk]
      have hκ : 0 ≤ Ridge.κ := by norm_num [Ridge.κ]
      exact (e_mono (neg_nonpos.mpr (mul_nonneg hκ (Nat.cast_nonneg m)))).trans_eq
        (by simp [e])
    have hb := k.drop_bounds j y (by decide : 0≤11)
    have hf := (mul_le_of_le_one_left hb.1 he).trans hb.2
    exact mul_le_of_le_one_right (by positivity) hf
  · refine le_trans ?_ (le_add_of_nonneg_right (Ridge.fast_nn _ _ _ _))
    have he : e (-(k.κ*m)) ≤ ridge_late20 j := by
      apply e_mono
      rw [hk]
      unfold Ridge.κ
      push_cast at hd ⊢
      linarith only [hd]
    rw [layer,p.common_value hm j y (by decide : 0≤11),Ray.charge_strip hy ht hinc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he
      (mul_nonneg (k.drop_bounds j y (by decide : 0≤11)).1 (by positivity)))
    ring

theorem ridge_tick20 (hm : p.fits) (ha : p.α=Ridge.α) (hk : k.κ=Ridge.κ)
    (ht : 1 ≤ θ) (h : backLow θ (m+1) y) (hy : y < top) (hx : collatzAccel y < top)
    (hn : m < Ridge.M)
    (hl : Ridge.β m + Ridge.g * bits y ≤ Ridge.D) :
    (y:ℝ)^(Ridge.c-1)*k.ridge_fund20 m (left θ (collatzAccel y)) y ≤
      (y:ℝ)^(Ridge.c-1)*k.ridge_fund20 m (horizon θ y) y + (k.ridge_baseline θ y + p.ridge_bill20 θ y) := by
  have h₁ (n : ℕ) (hh : n ≤ horizon θ y) :
      (y:ℝ)^(Ridge.c-1)*k.ridge_fund20 m (left θ (collatzAccel y)) y ≤
      (y:ℝ)^(Ridge.c-1)*k.ridge_fund20 m n y + ∑ j ∈ range n, p.ridge_insert20 j θ y := by
    induction n with
    | zero =>
      rw [sum_range_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (k.ridge_fund20_anti p m y (Nat.zero_le (left θ (collatzAccel y)))) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    | succ n ih =>
      by_cases h' : left θ (collatzAccel y) ≤ n
      · have he := p.ridge_price20_at hm ha hk ht h hy hn hl (difference_incident ht hy hx h' hh)
        rw [sum_range_succ]
        linarith only [ih (by omega),he]
      · exact (mul_le_mul_of_nonneg_left
          (k.ridge_fund20_anti p m y (show n+1 ≤ left θ (collatzAccel y) by omega))
          (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) y) (Ridge.c-1))).trans (le_add_of_nonneg_right
            (sum_nonneg (fun j _ => p.ridge_insert20_nn j ht y)))
  refine (h₁ _ le_rfl).trans (add_le_add le_rfl ?_)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (horizon_bound θ y))
    (fun j _ _ => p.ridge_insert20_nn j ht y)).trans ?_
  simp only [ridge_insert20,sum_add_distrib,ridge_baseline,Ridge.short,ridge_lines20,ridge_bill20]
  exact add_le_add (le_add_of_nonneg_right (Ridge.fast_nn θ 14233 13130 y)) le_rfl


theorem ridge_charge20 (G : Grid) (hm : p.fits) (j : ℕ) (hj : j<8980) :
    G.law.avg (fun i => ∑ x ∈ range roof, p.ridge_marked20 j (G.cut i) x) ≤
      Ridge.stripRate * p.μ 0 / (44*2^20) := by
  have h := Ridge.cover G hj (p.weighted_nn (j+1))
  have he := e_pos (1.585*Ridge.c*(j+1:ℕ))
  have h₀ := h.trans (mul_le_mul_of_nonneg_left (p.common_weight hm j)
    (mul_nonneg Ridge.strip_nn he.le))
  simp only [ridge_marked20,← mul_sum]
  rw [Ray.avg_mul]
  refine (mul_le_mul_of_nonneg_left h₀ (ridge_scale20_nn j)).trans_eq ?_
  have h₁ : e (-(1.585*Ridge.c)*(j+1:ℕ)-20)*e (1.585*Ridge.c*(j+1:ℕ)) =
      ((2:ℝ)^20)⁻¹ := by
    rw [← e_add,show -(1.585*Ridge.c)*(↑(j+1:ℕ):ℝ)-20+1.585*Ridge.c*(j+1:ℕ) =
      -((20:ℕ):ℝ) by push_cast;ring,e_neg,e_nat]
  unfold ridge_scale20
  rw [div_eq_mul_inv _ (44*_),mul_inv,← h₁]
  ring

theorem ridge_price20 (G : Grid) (hm : p.fits) :
    G.law.avg (fun i => ∑ x ∈ range roof, p.ridge_bill20 (G.cut i) x) ≤
      8980 * (Ridge.stripRate * p.μ 0 / (44*2^20)) := by
  have hf (i : ℕ) : (∑ x ∈ range roof, p.ridge_bill20 (G.cut i) x) =
      ∑ j ∈ range 8980, ∑ x ∈ range roof, p.ridge_marked20 j (G.cut i) x := sum_comm
  simp only [hf]
  rw [Ray.avg_sum]
  refine (sum_le_sum (fun j hj => p.ridge_charge20 G hm j (mem_range.mp hj))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

theorem ridge_price_lines (G : Grid) (hm : p.fits) (ha : p.α=Ridge.α)
    (hk : k.κ=Ridge.κ) :
    G.law.avg (fun i => ∑ x ∈ range roof, k.ridge_lines20 (G.cut i) x) ≤
      Ridge.stripRate * e (178*Ridge.κ) * (p.μ 0/17) := by
  have h (j : ℕ) (hj : j<8980) :
      G.law.avg (fun i => ∑ x ∈ range roof, ridge_late20 j*k.layer 0 j Ridge.c (G.cut i) x)
      ≤ Ridge.stripRate * e (178*Ridge.κ) * (e (p.s*(j+1:ℕ))*p.δ j 0) := by
    have h₀ := Ridge.cover G hj (V:=fun x => k.drop j x 0)
      (fun x => (k.drop_bounds j x (by decide)).1)
    rw [p.common_drop hm j (by decide)] at h₀
    simp only [← mul_sum]
    rw [Ray.avg_mul]
    refine (mul_le_mul_of_nonneg_left h₀ (e_pos (178*Ridge.κ-1.48*Ridge.κ*(j+1:ℕ))).le).trans ?_
    have he : e (178*Ridge.κ-1.48*Ridge.κ*(j+1:ℕ))*e (1.585*Ridge.c*(j+1:ℕ)) ≤
        e (178*Ridge.κ)*e (p.s*(j+1:ℕ)) := by
      rw [← e_add,← e_add]
      apply e_mono
      rw [s,ha,hk]
      unfold Ridge.κ Ridge.α Ridge.c
      linarith only [Nat.cast_nonneg (α:=ℝ) (j+1)]
    linarith only [mul_le_mul_of_nonneg_right he
      (mul_nonneg Ridge.strip_nn (p.δ_nn j (by decide : 0≤11)))]
  have hf (i : ℕ) : (∑ x ∈ range roof, k.ridge_lines20 (G.cut i) x) = ∑ j ∈ range 8980,
      ∑ x ∈ range roof, ridge_late20 j * k.layer 0 j Ridge.c (G.cut i) x := sum_comm
  simp only [hf]
  rw [Ray.avg_sum]
  refine (sum_le_sum (fun j hj => h j (mem_range.mp hj))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (p.record_bound 8980 (by decide))
    (mul_nonneg Ridge.strip_nn (e_pos _).le)

#print axioms ridge_tick20
#print axioms ridge_price20
#print axioms ridge_price_lines
end Rule
end Kernel

namespace Ridge
variable {k : Kernel} (p : k.Rule)

def totalFee (μ : ℝ) := stripRate*e (178*κ)*(μ/17) + 1/10^9 +
    8980 * (stripRate * μ / (44*2^20)) + 20*μ/2^13

theorem arithmetic (μ : ℝ) (hμ : 0.000900 ≤ μ) :
    0.000342 + totalFee μ ≤ openingGain μ := by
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
  unfold totalFee stripRate openingGain
  linarith only [h₁,h₂,h₃,h₄,h₅,hμ,shift_small]

def sites (k : Kernel) (x : ℕ) := k.value x 0
def invoice (θ : ℝ) (x : ℕ) :=
  k.ridge_baseline θ x+p.ridge_bill20 θ x+dropped (sites k) x

theorem invoice_nn {θ : ℝ} (ht : 1≤θ) (x : ℕ) : 0 ≤ invoice p θ x :=
  add_nonneg (add_nonneg (k.ridge_baseline_nn ht x) (p.ridge_bill20_nn ht x))
    (drop_nn (fun z => k.value_nonneg z (by decide)) x)

theorem fit {T : ℕ → ℕ} (hc : Profile.Checked Profile.second T) : (process hc).fits := by
  rw [Kernel.Rule.fits,table_period]
  exact pow_dvd_pow 3 (by decide : 20≤21)

theorem mean_eq (hm : p.fits) :
    Ray.normalizedMean 21 (sites k) = p.μ 0 := by
  obtain ⟨m,he⟩ := hm
  have hp : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at he
    exact (by positivity : (3:ℕ)^21≠0) he
  rw [Kernel.real_mean,he]
  exact Kernel.avg_replicate m hp (fun x d => p.periodic x 0 d (by decide))

theorem site_mod (hm : p.fits) (x : ℕ) : sites k (x%3^21) = k.value x 0 := by
  obtain ⟨m,he⟩ := hm
  have hp : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at he
    exact (by positivity : (3:ℕ)^21≠0) he
  rw [he]
  exact Kernel.spatial (f:=sites k) m hp (fun y d => p.periodic y 0 d (by decide)) x

theorem accounts (G : Grid) (v : Duration.Profile) (hm : p.fits) (ha : p.α=α)
    (hk : k.κ=κ) :
    G.law.avg (fun i => ∑ x ∈ range roof, invoice p (G.cut i) x) ≤ totalFee (p.μ 0) := by
  have h₁ := G.law.uniform _ _ (fun i hi => short_bound v (G.support i hi))
  have h₂ := drop_bound (sites k) (fun x => k.value_nonneg x (by decide))
  rw [mean_eq p hm] at h₂
  rw [G.law.add] at h₁
  simp only [invoice,Kernel.ridge_baseline,sum_add_distrib]
  rw [G.law.add,G.law.add,G.law.add,G.law.add,G.law.const]
  unfold totalFee
  linarith only [p.ridge_price_lines G hm ha hk,p.ridge_price20 G hm,h₁,h₂]

theorem positive (G : Grid) (v : Duration.Profile) (hm : p.fits) (ha : p.α=α)
    (hk : k.κ=κ) (hμ : 0.000900 ≤ p.μ 0) :
    0.000342 + G.law.avg (fun i => ∑ x ∈ range roof, invoice p (G.cut i) x) ≤
      G.law.avg (fun i => ∑ x ∈ range roof, start (sites k) (G.cut i) x) := by
  refine (add_le_add le_rfl (accounts p G v hm ha hk)).trans ((arithmetic _ hμ).trans ?_)
  rw [← mean_eq p hm]
  exact start_bound G _ (fun x => k.value_nonneg x (by decide)) (fun x => k.value_le x (by decide))

#print axioms arithmetic
#print axioms positive
end Ridge

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
