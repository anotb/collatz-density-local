module
public import D37RidgePlan20
public import D37OriginTotal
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

def fast (θ t u : ℝ) (y : ℕ) :=
  ∑ n ∈ earlyDates u, if backLow θ n y ∧ e t ≤ y then (y:ℝ)^(c-1) else 0

def short (θ : ℝ) (y : ℕ) :=
  ∑ j ∈ range 8980, fast θ (1.58496*(21+(j+1:ℕ))) (1.48*(j+1:ℕ)-177) y

def escaped (θ : ℝ) (y : ℕ) := fast θ 14233 13130 y

variable {θ t u : ℝ} {m n y : ℕ}

theorem fast_nn (θ t u : ℝ) (y : ℕ) : 0 ≤ fast θ t u y :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem short_nn (θ : ℝ) (y : ℕ) : 0 ≤ short θ y :=
  sum_nonneg fun _ _ => fast_nn _ _ _ _

theorem fast_ge (h : backLow θ n y) (hn : n<135920)
    (ha : (n:ℝ) ≤ u) (hy : e t ≤ y) : (y:ℝ)^(c-1) ≤ fast θ t u y := by
  have hi : n∈earlyDates u := mem_filter.mpr ⟨mem_range.mpr hn,ha⟩
  refine le_trans ?_ (single_le_sum (f:=fun m => if backLow θ m y ∧ e t ≤ y
    then (y:ℝ)^(c-1) else 0) (fun _ _ => by split <;> positivity) hi)
  rw [ite_eq_left (And.intro h hy)]

theorem fast_bound (w : Duration.Profile) (hθ : 1≤θ ∧ θ≤3) (ht : 0≤t) (u : ℝ) :
    (∑ y ∈ range roof, fast θ t u y) ≤ e (47+(0.53534-0.945)*t+0.437705*u) := by
  let S := fun n => (range roof).filter (fun y => backLow θ n y ∧ e t ≤ y)
  have H (n : ℕ) : Duration.History t 48 n (S n) := by
    refine ⟨fun y hy => (mem_filter.mp hy).2.1.1,
      fun y hy => (mem_filter.mp hy).2.1.2.1,
      fun y hy => (mem_filter.mp hy).2.2,
      fun y hy => (mem_filter.mp hy).2.1.above hθ,
      fun y hy => (mem_filter.mp hy).2.1.below hθ⟩
  have hb (n : ℕ) (hn : n∈earlyDates u) :
      (∑ y ∈ S n, (y:ℝ)^(c-1)) ≤ e (29+(0.53534-0.945)*t+0.437705*u) := by
    have h := w.estimate (c:=c) (r:=0) (H n) ht (by norm_num) le_rfl (by norm_num)
      (by norm_num [c])
    simp only [neg_zero,Real.rpow_zero,mul_one,sub_zero,show 1-c=(0.945:ℝ) by norm_num [c]] at h
    rw [show c-1=-(0.945:ℝ) by norm_num [c]]
    have hp : (48:ℝ) ≤ e 6 := by
      have h₀ := e_nat 6
      norm_num at h₀
      linarith only [h₀]
    refine h.trans ((mul_le_mul_of_nonneg_right hp (e_pos _).le).trans ?_)
    rw [← e_add]
    exact e_mono (by linarith only [(mem_filter.mp hn).2])
  have hc : ((earlyDates u).card:ℝ) ≤ e 18 := by
    have h : (earlyDates u).card ≤ 2^18 :=
      (card_le_card (filter_subset _ (range 135920))).trans (by rw [card_range];decide)
    rw [show (18:ℝ)=(↑(18:ℕ):ℝ) by norm_num,e_nat]
    exact_mod_cast h
  unfold fast
  rw [sum_comm]
  simp only [← sum_filter]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (e_pos _).le).trans_eq ?_
  rw [← e_add]
  congr 1
  ring

theorem short_bound (w : Duration.Profile) (hθ : 1≤θ ∧ θ≤3) :
    (∑ y ∈ range roof, short θ y) + (∑ y ∈ range roof, escaped θ y) ≤ 1/10^9 := by
  have h₀ : (∑ y ∈ range roof, escaped θ y) ≤ ((2:ℝ)^36)⁻¹ :=
    (fast_bound w hθ (by norm_num : (0:ℝ)≤14233) _).trans (e_down 36 (by norm_num))
  have h₁ : (∑ y ∈ range roof, short θ y) ≤
      ∑ _ ∈ range 8980, ((2:ℝ)^44)⁻¹ := by
    unfold short
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    refine (fast_bound w hθ (by positivity) _).trans (e_down 44 ?_)
    norm_num
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  refine (add_le_add h₁ h₀).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  norm_num

/-- One progression in the low-drop estimate. The actual first residue
does not cost an extra term, since the stated floor is one full period. -/
theorem progression {S : Finset ℕ} {Q r : ℕ} {L : ℝ} (hQ : 0<Q) (hL : 0≤L)
    (h : ∀ x ∈ S, Q ≤ x ∧ (x:ℝ)≤L ∧ x%Q=r) :
    (∑ x ∈ S, (x:ℝ)^(c-1)) ≤ (L^c/c)/Q := by
  let f := fun x : ℕ => x/Q
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hf : Set.InjOn f S := by
    intro x hx y hy he
    change x/Q=y/Q at he
    have hx' := Nat.mod_add_div x Q
    rw [(h x hx).2.2,he,← (h y hy).2.2,Nat.mod_add_div] at hx'
    exact hx'.symm
  have hlo (x : ℕ) (hx : x∈S) : 0 < f x :=
    (Nat.le_div_iff_mul_le hQ).mpr (by change 1*Q≤x;rw [one_mul];exact (h x hx).1)
  have hup (x : ℕ) : (f x:ℝ)*Q ≤ x := by
    exact_mod_cast (Nat.div_mul_le_self x Q)
  have h₁ : (∑ m ∈ S.image f, (m:ℝ)^c/m) ≤ (L/Q)^c/c := by
    apply shell_sum (by norm_num [c]) (by norm_num [c]) (by positivity)
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact ⟨hlo _ hx,(le_div_iff₀ hq).mpr ((hup x).trans (h x hx).2.1)⟩
  rw [sum_image hf] at h₁
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h₁
    (by positivity : 0≤(Q:ℝ)^(c-1))).trans_eq ?_)
  · rw [sum_mul]
    apply sum_le_sum
    intro x hx
    have hx₀ : 0<(f x:ℝ) := by exact_mod_cast hlo _ hx
    rw [← Real.rpow_sub_one hx₀.ne',← Real.mul_rpow hx₀.le hq.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hup x) (by norm_num [c])
  · rw [Real.div_rpow hL hq.le,Real.rpow_sub_one hq.ne']
    have hp : 0<c := by norm_num [c]
    field_simp

def dropped (V : ℕ → ℝ) (x : ℕ) :=
  if 3^21≤x ∧ β M+g*bits x≤D then e (-β M)*V (x%3^21)*(x:ℝ)^(c-1) else 0

theorem drop_nn {V : ℕ → ℝ} (hv : ∀ x, 0≤V x) (x : ℕ) : 0≤dropped V x := by
  rw [dropped]
  split
  · exact mul_nonneg (mul_nonneg (e_pos _).le (hv _)) (by positivity)
  · exact le_rfl

theorem drop_bound (V : ℕ → ℝ) (hv : ∀ x, 0≤V x) :
    (∑ x ∈ range roof, dropped V x) ≤ 20*Ray.normalizedMean 21 V/2^13 := by
  let S := (range roof).filter (fun x => 3^21≤x ∧ β M+g*bits x≤D)
  let L := e ((β M-13)/c)
  have hc : 0<c := by norm_num [c]
  have hL : 0≤L := (e_pos _).le
  have he : e (-β M) * L^c = ((2:ℝ)^13)⁻¹ := by
    unfold L
    have h : (e ((β M-13)/c))^c = e (β M-13) := by
      rw [e,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),div_mul_cancel₀ _ hc.ne']
      rfl
    rw [h,← e_add,show -β M+(β M-13) = -((13:ℕ):ℝ) by push_cast;ring,e_neg,e_nat]
  have hh (x : ℕ) (hx : x ∈ S) : 3^21 ≤ x ∧ (x:ℝ) ≤ L := by
    obtain ⟨hl,hu⟩ := (mem_filter.mp hx).2
    have hp : 0 < x := (by positivity : 0 < (3:ℕ)^21).trans_le hl
    refine ⟨hl,(e_bits hp).symm.trans_le (e_mono ((le_div_iff₀ hc).mpr ?_))⟩
    have hd := discard hu
    unfold c
    linarith only [hd]
  unfold dropped
  rw [← sum_filter]
  change (∑ x ∈ S, e (-β M)*V (x%3^21)*(x:ℝ)^(c-1)) ≤ _
  rw [← sum_fiberwise_of_maps_to (t:=range (3^21)) (g:=fun x => x%3^21)
    (fun x _ => mem_range.mpr (Nat.mod_lt x (by positivity))),Ray.normalizedMean,
    mul_sum,sum_div]
  apply sum_le_sum
  intro r _
  have hb := progression (S:=S.filter (fun x => x%3^21 = r)) (r:=r) (Q:=3^21)
    (by positivity) hL (fun x hx => ⟨(hh x (mem_filter.mp hx).1).1,
      (hh x (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb
    (mul_nonneg (e_pos (-β M)).le (hv r))).trans ?_)
  · rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2])
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    have hnn := hv r
    calc
      _ = ((2:ℝ)^13)⁻¹ / c * (V r / 3^21) := by rw [← he];ring
      _ ≤ _ := by unfold c;linarith only [hnn]

#print axioms short_bound
#print axioms drop_bound
end Ridge

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
