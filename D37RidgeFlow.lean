module
public import D37RidgeFee
public import D37RidgeVisit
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
variable {k : Kernel} (p : k.Rule) {x y m n : ℕ} {θ : ℝ}

structure Valid {k : Kernel} (p : k.Rule) : Prop where
  plain : k.credit=false
  rate : k.a=189/200
  discount : k.κ=κ
  level : p.α=α
  periods : p.fits

def Table : Prop :=
  ∃ (k : Kernel) (p : k.Rule), Valid p ∧ 0.000900 ≤ p.μ 0

theorem table {T : ℕ → ℕ} (hc : Profile.Checked Profile.second T)
    (ht : Profile.HasTotal Profile.second T) : Table :=
  ⟨engine hc,process hc,⟨rfl,rfl,rfl,rfl,fit hc⟩,mean hc ht⟩

theorem table_flexible {T : ℕ → ℕ} {q : Profile.Config}
    (hc : Profile.Checked q T) (ht : Profile.HasTotal q T)
    (hr : Profile.Rate q (189/200) α) (hn : q.n=3^19)
    (hv : q.vmax≤1525743616) (hs : 3152037862702040≤q.total) : Table := by
  let k : Kernel := ⟨189/200,κ,false,
    fun x _ => Profile.profile q (189/200) T x,by norm_num,
    fun x _ h _ => ⟨Profile.profile_pos hr hc h,Profile.profile_upper hr hc x⟩⟩
  let p : k.Rule := Kernel.unrestricted hc hr rfl rfl (fun _ _ => rfl)
  have hq : p.Q=3^20 := by change 3*q.n=3^20;rw [hn];decide
  have hf : p.fits := by rw [Kernel.Rule.fits,hq];exact pow_dvd_pow 3 (by decide : 20≤21)
  refine ⟨k,p,⟨rfl,rfl,rfl,rfl,hf⟩,?_⟩
  have ho : q.n%2=1 := by rw [hn];decide
  have h := Profile.weighted_total hc ho ht (189/200)
  rw [show -(189/200:ℝ)=c-1 by norm_num [c],
    Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one] at h
  let f := Profile.profile q (189/200) T
  have hh : (3152037862702040:ℝ)*(1+e c/2) ≤
      (∑ i ∈ range (3*q.n), f i)*1525743616 := by
    have he := e_pos c
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
      (by positivity : 0 ≤ 1+e c/2)).trans (h.trans ?_)
    have hnn : 0 ≤ ∑ i ∈ range (3*q.n), f i :=
      sum_nonneg fun i _ => div_nonneg (Profile.v_nn _ _ _ i) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv) hnn
  have he (x : ℕ) : k.value x 0 = f x :=
    Kernel.unrestricted_value (k:=k) (c:=q) (s:=189/200) (U:=T) (fun _ _ => rfl) _ _
  rw [Kernel.Rule.μ,Kernel.avg,hq]
  simp only [he]
  rw [hn] at hh
  rw [show 3*(3:ℕ)^19=3^20 by decide] at hh
  push_cast
  linarith only [hh,y_rate.1]

def cash (k : Kernel) (m n x : ℕ) := (x:ℝ)^(c-1)*k.ridge_fund20 m n x

include p in
theorem cash_nn (m n x : ℕ) : 0≤cash k m n x :=
  mul_nonneg (by positivity) (k.ridge_fund20_cap p m n x).1

include p in
theorem cash_full (m n x : ℕ) :
    cash k m n x ≤ e (-β m)*k.value x 0*(x:ℝ)^(c-1) := by
  rw [cash,mul_comm]
  exact mul_le_mul_of_nonneg_right (k.ridge_fund20_cap p m n x).2 (by positivity)

include p in
theorem cash_ceiling (m n x : ℕ) : cash k m n x ≤ (x:ℝ)^(c-1)*k.value x 0 := by
  have hb : e (-β m) ≤ 1 := by
    have h := nondecreasing (Nat.zero_le m)
    rw [zero] at h
    exact (e_mono (neg_nonpos.mpr h)).trans_eq (by simp [e])
  rw [mul_comm]
  exact (cash_full p m n x).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (k.value_nonneg _ (by decide)) hb) (by positivity))

include p in
theorem cash_offer (m n : ℕ) (hx : 0<x) :
    cash k m n x ≤ e (c*bits x-β m)/x := by
  refine (cash_full p m n x).trans ((mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (e_pos _).le (k.value_le x (by decide : 0≤11)))
      (by positivity)).trans_eq ?_)
  rw [show c-1= -(1-c) by ring,power_weight hx,← mul_div_assoc,
    mul_comm (e (-β m)),← e_add,sub_eq_add_neg]

theorem weighted_edge (h : Valid p) (hx : Odd x) (hy : Odd y) (he : collatzAccel y=x) :
    (x:ℝ)^(c-1)*k.w y ≤ (y:ℝ)^(c-1) := by
  have h₀ : 3*y+1 = 2^(Ray.valuation y)*x := by rw [← he];exact (two_pow_mul_collatzAccel y).symm
  rw [show c-1= -k.a by rw [h.rate];norm_num [c],Kernel.w]
  exact edge_scale (by exact_mod_cast hx.pos) (by exact_mod_cast hy.pos)
    (by positivity) k.ap (by exact_mod_cast h₀)

theorem move (h : Valid p) (hx : Odd x) (m n : ℕ) :
    cash k m (n+1) x ≤ ∑ y ∈ k.children 0 x, cash k (m+1) n y := by
  let z := k.carry x 0 * min (k.ridge_limit20 m) (k.ridge_limit20 m)
  let f := fun y l => k.flex k.ridge_limit20 (n+1) (m+1) y l z
  have hf (y l : ℕ) (hy : y%3=0) : f y l=0 := by
    rw [show f y l=k.flex k.ridge_limit20 (n+1) (m+1) y l z from rfl,
      Kernel.flex,k.no_move hy,zero_div]
  have hh := k.act_physical hx 0 f hf
  simp only [Kernel.tag,h.plain,Bool.false_eq_true,ite_false] at hh
  have he : e (-(k.κ*(↑(m+1:ℕ):ℝ))) = e (-(k.κ*m))/e k.κ := by
    rw [div_eq_mul_inv,← e_neg,← e_add]
    congr 1
    push_cast
    ring
  rw [cash,Kernel.ridge_fund20,Kernel.flex]
  change (x:ℝ)^(c-1)*(e (-(k.κ*m))*(k.act x 0 f/e k.κ)) ≤ _
  rw [hh,sum_div,mul_sum,mul_sum]
  apply sum_le_sum
  intro y hy
  have hs := k.mem.mp hy
  have hw := weighted_edge p h hx hs.1.1 hs.2
  have hc : f y 0 ≤ k.flex k.ridge_limit20 (n+1) (m+1) y 0 (k.ridge_limit20 (m+1)) :=
    k.full_cap _ _ _ y (by decide) _
  have hp : 0 ≤ (x:ℝ)^(c-1)*k.w y :=
    mul_nonneg (by positivity) (k.w_pos y).le
  have hn := (p.flex_cap k.ridge_limit20 k.ridge_limit20_pos (n+1) (m+1) y
    (by decide : 0≤11) (k.ridge_limit20_pos (m+1)).le).1
  have h₁ := (mul_le_mul_of_nonneg_left hc hp).trans (mul_le_mul_of_nonneg_right hw hn)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (div_nonneg (e_pos (-(k.κ*m))).le (e_pos k.κ).le)
  rw [cash,Kernel.ridge_fund20,he]
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

def due (k : Kernel) (θ : ℝ) (x : ℕ) :=
  if Active θ x then cash k (slot θ x) (horizon θ x) x else 0

def inflow (k : Kernel) (θ : ℝ) (y : ℕ) :=
  if Active θ (collatzAccel y) ∧ Link y then
    cash k (slot θ (collatzAccel y)+1) (left θ (collatzAccel y)) y else 0

include p in
theorem due_nn (θ : ℝ) (x : ℕ) : 0 ≤ due k θ x := by
  rw [due]
  split
  · exact cash_nn p _ _ _
  · exact le_rfl

theorem horizon_active (ht : 1≤θ) (h : Active θ x) :
    left θ x+1=horizon θ x :=
  Nat.sub_add_cancel ((horizon_test ht h.2.1.2 (by decide : 0<1)).mpr
    ((coord_one θ).trans_le h.2.1.1))

theorem current (h : Valid p) (ht : 1≤θ) :
    (∑ x ∈ range roof, due k θ x) ≤ ∑ y ∈ range roof, inflow k θ y := by
  let A := (range roof).filter (fun y => Active θ (collatzAccel y) ∧ Link y)
  have hs (y : ℕ) (hy : y∈A) : collatzAccel y ∈ range roof :=
    mem_range.mpr ((mem_filter.mp hy).2.1.2.1.2.trans_le top_roof)
  unfold inflow
  rw [← sum_filter,← sum_fiberwise_of_maps_to (s:=A) (g:=collatzAccel) hs]
  apply sum_le_sum
  intro x _
  by_cases ha : Active θ x
  · have he : A.filter (fun y => collatzAccel y=x) = k.children 0 x := by
      ext y
      rw [mem_filter,mem_filter,k.mem]
      have hl : k.accepts 0 y ↔ Link y := by simp [Kernel.accepts,h.plain,Link]
      rw [hl]
      constructor
      · exact fun hy => ⟨hy.1.2.2,hy.2⟩
      · rintro ⟨hy,rfl⟩
        exact ⟨⟨mem_range.mpr (hy.small ha.2.1.2),ha,hy⟩,rfl⟩
    rw [due,ite_eq_left ha,← horizon_active ht ha,he]
    refine (move p h ha.1.odd _ _).trans_eq ?_
    apply sum_congr rfl
    intro y hy
    rw [(k.mem.mp hy).2]
  · rw [due,ite_eq_right ha]
    exact sum_nonneg fun _ _ => cash_nn p _ _ _

#print axioms table_flexible
#print axioms move
#print axioms current
end Ridge

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
