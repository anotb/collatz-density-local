module
public import D37DeltaBloomFlowerForm
public import D37NormalCurve
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import D37PassBase
import Mathlib.Tactic.Ring

/-! Convert row costs to the bounds in the entropy inequality. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Flower
open Real Finset
open Nov (edge0 edge1 edge2 edge3 edge4 edge0_ok edge1_ok edge2_ok edge3_ok edge4_ok)
open Graph (R upper K upper_spec)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 65536

def growth (D old : ℕ) : ℝ := 2^(((D:ℝ)-old+1)/65536)

theorem credit_num (D old : ℕ) :
    (D:ℝ)-old+1 ≤ (↑(D+1-old) : ℝ) := by
  have h : D+1 ≤ D+1-old+old := by omega
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at hc
  linarith only [hc]

theorem power_real (w : ℕ) :
    (R:ℝ) * (2:ℝ)^((w:ℝ)/65536) ≤ (upper w : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 65536) (by decide) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      show (w:ℝ)/65536 * ((65536:ℕ):ℝ)=w by push_cast; field_simp,
      Real.rpow_natCast, mul_comm]
  have z := (Nat.cast_le (α := ℝ)).mpr (upper_spec w)
  simpa only [K,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using z

theorem growth_price (D old : ℕ) :
    (R:ℝ) * growth D old ≤ (upper (D+1-old) : ℝ) := by
  refine le_trans ?_ (power_real _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (credit_num D old) (by positivity))

def Packet.price (d : ℕ) (p : Packet) : ℝ :=
  (p.s.p:ℝ)/2^24 * (growth d p.old - 1)

def Chain.price (d : ℕ) (a : Chain) : ℝ :=
  (a.wt:ℝ) * (((d:ℝ)-a.old+1)/65536 + (a.ps.map (Packet.price d)).sum)

private theorem bound_sum {α : Type} (f : α → ℝ) (g : α → ℕ) (l : List α)
    (h : ∀ a, 1024*(R:ℝ)*65536 * f a ≤ (g a:ℝ)) :
    1024*(R:ℝ)*65536 * (l.map f).sum ≤ ((l.map g).sum:ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Nat.cast_add]
    exact add_le_add (h a) ih

theorem Packet.price_le (d : ℕ) (p : Packet) :
    1024*(R:ℝ)*65536 * p.price d ≤ (p.fee d : ℝ) := by
  let u := upper (d+1-p.old)
  have h : (u:ℝ) ≤ ((u-R:ℕ):ℝ) + (R:ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  have h' : (R:ℝ)*(growth d p.old - 1) ≤ ((u-R:ℕ):ℝ) := by
    rw [mul_sub,mul_one]
    exact sub_le_iff_le_add.mpr ((growth_price d p.old).trans h)
  have h'' := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) p.s.p)
  change 1024*(R:ℝ)*65536 * p.price d ≤ ((4*p.s.p*(u-R):ℕ):ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  unfold Packet.price
  linarith only [h'']

theorem Chain.price_le (d : ℕ) (a : Chain) :
    1024*(R:ℝ)*65536 * a.price d ≤ (a.fee d : ℝ) := by
  unfold Chain.price Chain.fee
  rw [mul_left_comm (1024*(R:ℝ)*65536) (a.wt:ℝ), Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  refine add_le_add ?_ (bound_sum _ _ _ (Packet.price_le d))
  have z := mul_le_mul_of_nonneg_left (credit_num d a.old) (Nat.cast_nonneg (α:=ℝ) R)
  linarith only [z]

theorem Good.price {P : ℕ → ℕ → ℕ → Prop} {k b d g x y : ℕ} {cs : List Chain}
    (h : Good P k b d g x y cs) :
    (cs.map (Chain.price d)).sum <
      ((g:ℝ)/1024) * (((d:ℝ) - upperCost (high d x y))/65536) := by
  have he : upperCost (high d x y) ≤ d := by
    by_contra q
    have a := h.bill
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge q),Nat.mul_zero] at a
    exact Nat.not_lt_zero _ a
  have hu := (Nat.cast_lt (α:=ℝ)).mpr h.bill
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub he] at hu
  have hz := lt_of_le_of_lt (bound_sum _ _ _ (Chain.price_le d)) hu
  have posR : (0:ℝ) < R := by norm_num [R]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1024*(R:ℝ)*65536 by positivity)
  linarith only [hz]

theorem high_bound {x y d m : ℕ} {L : Finset ℤ} (hm : 64 ≤ m)
    (hL : L.Nonempty) (hl : ∀ z ∈ L, Pass.rem m z = z)
    (ht : (2:ℝ)^m ≤ 2^34 * (L.card : ℝ))
    (factor : ∃ W : ℕ → ℝ, (∀ k : ℕ, k ≤ 2^64 → (k:ℝ) ≤ W k) ∧
      (∀ k : ℕ, 0 < k → k ≤ 2^64 →
        Gauss.shift (1359/512) ((k:ℝ)/2^64) ≤ ((k:ℝ)/2^64) * (W k/k)^4) ∧
      (∑ u ∈ L.image (Pass.rem (m-64)), Pass.cost L (m-64) m m W u) ≤
        2^(((d:ℝ)-((2*x+2*y)/4 : ℕ)+1)/65536)*L.card) :
    65536 * (∑ i ∈ Ico (m-64) m, Pass.raised L 0 i) ≤ (upperCost (high d x y) : ℝ) := by
  obtain ⟨W, hw, he, hz⟩ := factor
  have aux (line : Graph.Line) (line_ok : line.ok = true)
      (hc : line.c = 1359) (hr : line.r = 4) :
      65536 * (∑ i ∈ Ico (m-64) m, Pass.raised L 0 i) ≤ (line.cost (high d x y) : ℝ) := by
    refine Normal.ordinary_lift line_ok hL (Nat.sub_le ..) le_rfl hl ht
      (R:=growth d ((2*x+2*y)/4)) ?_ ?_ ?_ hz
    · rw [show high d x y = d+1-(2*x+2*y)/4 by unfold high; omega]
      exact growth_price ..
    · rw [show m-(m-64) = 64 by omega]
      exact hw
    · rw [show m-(m-64) = 64 by omega,hc,
        hr,Nat.cast_ofNat]
      exact he
  simp only [upperCost,Nat.cast_min,le_min_iff]
  exact ⟨aux edge0 edge0_ok rfl rfl, aux edge1 edge1_ok rfl rfl,
    aux edge2 edge2_ok rfl rfl, aux edge3 edge3_ok rfl rfl, aux edge4 edge4_ok rfl rfl⟩

#print axioms Good.price
#print axioms high_bound
end CollatzLocal.Narrow.DensityRoute.Port.Flower
end
end

/-! Combine the moving windows by their certified weights and individual slopes. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Flower
open Finset Real
open Graph (width)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {k b d g m : ℕ} {L : Finset ℤ}

def interest (m : ℕ) (L : Finset ℤ) (p : Packet) : ℝ :=
  (p.s.g:ℝ)/1024 * ∑ i ∈ Ico (m-p.h) (m-p.f), Pass.raised L 0 i

def value (m : ℕ) (L : Finset ℤ) (a : Chain) : ℝ :=
  (a.wt:ℝ) * (a.ps.map (interest m L)).sum

theorem interest_eq (p : Packet) :
    interest m L p = ∑ i ∈ Ico 0 m,
      (p.hit m i:ℝ) * (Pass.raised L 0 i / 1024) := by
  unfold interest
  rw [mul_sum]
  have sub : Ico (m-p.h) (m-p.f) ⊆ Ico 0 m := by
    intro i hi
    simp only [mem_Ico] at hi ⊢
    omega
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro i hi
    rw [Packet.hit, ite_eq_left (mem_Ico.mp hi)]
    ring
  · intro i _ hi
    have hu : ¬ (m-p.h ≤ i ∧ i < m-p.f) := fun h => hi (mem_Ico.mpr h)
    simp only [Packet.hit,ite_eq_right hu,Nat.cast_zero,zero_mul]

theorem distribute {α : Type} (l : List α) (m : ℕ) (d : ℕ → ℝ)
    (F : α → ℝ) (p : α → ℕ → ℕ)
    (h : ∀ x, F x = ∑ i ∈ Ico 0 m, (p x i : ℝ)*d i) :
    (l.map F).sum = ∑ i ∈ Ico 0 m, ((l.map (fun x => p x i)).sum : ℝ)*d i := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,h x,Nat.cast_add,add_mul,sum_add_distrib]

theorem value_eq (a : Chain) :
    value m L a = ∑ i ∈ Ico 0 m,
      (a.hit m i:ℝ) * (Pass.raised L 0 i / 1024) := by
  unfold value
  rw [distribute a.ps m (fun i => Pass.raised L 0 i / 1024)
    (interest m L) (fun p i => p.hit m i) interest_eq, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Chain.hit, Nat.cast_mul, mul_assoc]

theorem sum_bound {P : ℕ → ℕ → ℕ → Prop} {x y : ℕ} {cs : List Chain}
    (hk : Good P k b d g x y cs)
    (hL : L.Nonempty) (hm : m = width k) :
    (g:ℝ)/1024 *
      (∑ i ∈ Ico 0 (m-64), Pass.raised L 0 i) ≤ (cs.map (value m L)).sum := by
  have hf := distribute cs m (fun i => Pass.raised L 0 i / 1024)
    (value m L) (fun a i => a.hit m i) value_eq
  rw [hf,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=Ico 0 (m-64)) ?_ ?_)
  · refine sum_le_sum (fun i hi => ?_)
    have he := hk.cover i (by rw [←hm];exact (mem_Ico.mp hi).2)
    rw [← hm] at he
    have hv := Pass.raised_nonneg hL (le_refl (0:ℝ)) i
    have hg := (Nat.cast_le (α:=ℝ)).mpr he
    refine le_trans ?_
      (mul_le_mul_of_nonneg_right hg (div_nonneg hv (by norm_num : (0:ℝ) ≤ 1024)))
    exact le_of_eq (by ring)
  · exact Ico_subset_Ico_right (Nat.sub_le m 64)
  · intro i _ _
    have hv := Pass.raised_nonneg hL (le_refl (0:ℝ)) i
    exact mul_nonneg (by positivity) (div_nonneg hv (by norm_num))

#print axioms sum_bound
end CollatzLocal.Narrow.DensityRoute.Port.Flower
end
end
