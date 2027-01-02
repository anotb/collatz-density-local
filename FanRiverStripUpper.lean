module
public import FanRiverStripGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

private theorem stripCost {q : ℕ} (hq : Odd q) (s e v k : ℕ)
    (W : ℕ → ℝ) (hp : ∀ y, W (y+q)=W y) (hn : ∀ y, 0≤W y)
    (S : Finset ℕ) (hs : S ⊆ stripClass s e v k q)
    (b : ℝ) (hb : 0≤b)
    (hbound : ∀ y ∈ S, (y:ℝ)^(-(463/500:ℝ))≤b) :
    (∑ y ∈ S, (y:ℝ)^(-(463/500:ℝ))*W y) ≤ b*k*(∑ i ∈ range q, W i) := by
  calc
    _ ≤ ∑ y ∈ S, b*W y := sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_right (hbound y hy) (hn _)
    _ ≤ ∑ y ∈ stripClass s e v k q, b*W y :=
      sum_le_sum_of_subset_of_nonneg hs fun y _ _ => mul_nonneg hb (hn _)
    _ = _ := by rw [← mul_sum,stripClass_sum hq s e v k W hp,mul_assoc]

private theorem stripRate : (2:ℝ)^(-(463/500:ℝ)) ≤ 53/100 := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),inv_le_comm₀ (by positivity) (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (500:ℕ)≠0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    show (463/500:ℝ)*(500:ℕ)=(463:ℕ) by norm_num,Real.rpow_natCast]
  rw [inv_div,div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel : (100:ℕ)^500 ≤ 2^463*53^500)

private theorem stripOctave {q l : ℕ} (hq : Odd q) (hl : l=81*q)
    (W : ℕ → ℝ) (hp : ∀ y, W (y+q)=W y) (hn : ∀ y, 0≤W y)
    (i : ℕ) (S : Finset ℕ)
    (hs : ∀ y ∈ S, 2^i*l≤y ∧ y<2^(i+1)*l ∧ collatzAccel y<3*l) :
    (∑ y ∈ S, (y:ℝ)^(-(463/500:ℝ))*W y)
      ≤ ((53/100:ℝ)^i*(l:ℝ)^(-(463/500:ℝ)))*41*(∑ y ∈ range q, W y) := by
  have hqp := Nat.odd_iff.mp hq
  have hpos : 0<l := by omega
  apply stripCost hq (2^i*l) (i+1) (Source.Ray.root (i+1)) 41 W hp hn S _
    _ (by positivity)
  · intro y hy
    have hh : 0 < (2:ℝ)^i*(l:ℝ) := by positivity
    have he : (2:ℝ)^i*(l:ℝ) ≤ y := by exact_mod_cast (hs y hy).1
    refine (Real.rpow_le_rpow_of_nonpos hh he (by norm_num : -(463/500:ℝ)≤0)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (i:ℝ),
        Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) stripRate i)
      (by positivity)
  · intro y hy
    obtain ⟨hlo,hhi,hu⟩ := hs y hy
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo,hhi.trans_le ?_⟩,?_⟩
    · rw [pow_succ,hl]
      have h : 2^i*2*(81*q) ≤ 2^i*(81*q)+2^i*2*(41*q) := by
        convert Nat.mul_le_mul_left (2^i*q) (by decide : (162:ℕ)≤163) using 1 <;> ring
      exact h
    · rw [← Source.Ray.congr_gate,Source.Ray.gated]
      by_contra! he
      have ht : 2^(Source.Ray.valuation y)*collatzAccel y=3*y+1 :=
        two_pow_mul_collatzAccel _
      have hv := (Nat.mul_le_mul_right (collatzAccel y)
        (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) he)).trans_lt
          (Nat.mul_lt_mul_of_pos_left hu (Nat.two_pow_pos _))
      rw [ht,show 2^i*(3*l)=3*(2^i*l) by ring] at hv
      omega

private theorem stripBounded {q l : ℕ} (hq : Odd q) (hl : l=81*q)
    (W : ℕ → ℝ) (hp : ∀ y, W (y+q)=W y) (hn : ∀ y, 0≤W y)
    (n : ℕ) (S : Finset ℕ)
    (hs : ∀ y ∈ S, l≤y ∧ collatzAccel y<3*l)
    (hS : ∀ y ∈ S, y<2^n*l) :
    (∑ y ∈ S, (y:ℝ)^(-(463/500:ℝ))*W y)
      ≤ 4100/47*(1-(53/100:ℝ)^n)*(l:ℝ)^(-(463/500:ℝ))*(∑ y ∈ range q, W y) := by
  induction n generalizing S with
  | zero =>
    have he : S=∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      (not_lt_of_ge (hs y hy).1) (by simpa using hS y hy)
    simp [he]
  | succ n ih =>
    rw [← sum_filter_add_sum_filter_not S (fun y => y<2^n*l)]
    have h1 := ih (S.filter fun y => y<2^n*l)
      (fun y hy => hs _ (mem_filter.mp hy).1)
      (fun _ hy => (mem_filter.mp hy).2)
    have h2 := stripOctave hq hl W hp hn n (S.filter fun y => ¬ y<2^n*l)
      (fun y hy => ⟨le_of_not_gt (mem_filter.mp hy).2,hS _ (mem_filter.mp hy).1,
        (hs _ (mem_filter.mp hy).1).2⟩)
    exact (add_le_add h1 h2).trans_eq (by rw [pow_succ];ring)

theorem stripIncrement {q l : ℕ} (hq : Odd q) (hl : l=81*q)
    (W : ℕ → ℝ) (hp : ∀ y, W (y+q)=W y) (hn : ∀ y, 0≤W y)
    (S : Finset ℕ) (hs : ∀ y ∈ S, l≤y ∧ collatzAccel y<3*l) :
    (∑ y ∈ S, (y:ℝ)^(-(463/500:ℝ))*W y)
      ≤ 4100/3807*(l:ℝ)^(37/500:ℝ)*((∑ y ∈ range q, W y)/q) := by
  have hqp := Nat.odd_iff.mp hq
  have hlp : 0 < l := by omega
  have hqr : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlr : 0 < (l:ℝ) := by exact_mod_cast hlp
  let n := S.sup id
  have hS (y) (hy : y ∈ S) : y < 2^n*l :=
    (show y≤n from le_sup (f:=id) hy).trans_lt
      (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hlp))
  refine (stripBounded hq hl W hp hn n S hs hS).trans ?_
  have hu : 1-(53/100:ℝ)^n ≤ 1 := sub_le_self _ (by positivity)
  have hw : 0 ≤ ∑ y ∈ range q, W y := sum_nonneg fun y _ => hn y
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤4100/47))
    (by positivity : 0≤(l:ℝ)^(-(463/500:ℝ)))) hw).trans_eq ?_
  rw [show -(463/500:ℝ)=(37/500:ℝ)-1 by norm_num, Real.rpow_sub_one hlr.ne']
  have hlq : (l:ℝ)=81*q := by exact_mod_cast hl
  rw [hlq]
  field_simp
  ring


theorem stripNegative (W : ℕ → ℝ) (hp : ∀ y, W (y+3^18)=W y) (hn : ∀ y, 0≤W y)
    (S : Finset ℕ) (hs : ∀ y ∈ S, Odd y ∧ y<3^23 ∧ 3^23≤collatzAccel y) :
    (∑ y ∈ S, (y:ℝ)^(-(463/500:ℝ))*W y)
      ≤ 7/54*((3^23:ℕ):ℝ)^(37/500:ℝ)*((∑ y ∈ range (3^18), W y)/((3^18:ℕ):ℝ)) := by
  have hb (y : ℕ) (hy : y ∈ S) : 2*3^22≤y ∧ y%4=3 := by
    obtain ⟨ho,hlo,hhi⟩ := hs y hy
    have hv : Source.Ray.valuation y=1 := by
      have hpos := (Source.Ray.isOdd y).mpr ho
      by_contra! h
      have ht := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2≤Source.Ray.valuation y by omega))
        hhi
      rw [show 2^(Source.Ray.valuation y)*collatzAccel y=3*y+1 from
        two_pow_mul_collatzAccel _] at ht
      omega
    have he : 2^(Source.Ray.valuation y)*collatzAccel y=3*y+1 :=
      two_pow_mul_collatzAccel _
    rw [hv] at he
    have hu : ¬ 4 ∣ 3*y+1 := fun h => (show ¬1<Source.Ray.valuation y by omega)
      ((Source.Ray.gated 1 y).mp h)
    have ho' := Nat.odd_iff.mp ho
    omega
  have hsub : S ⊆ stripClass (2*3^22) 2 3 21 (3^18) := by
    intro y hy
    have h := (hs y hy).2.1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(hb y hy).1,by omega⟩,
      (show y%4=3 from (hb y hy).2)⟩
  refine (stripCost (Nat.odd_iff.mpr (by decide)) _ _ _ _ W hp hn S hsub
    (3/2*((3^23:ℕ):ℝ)^(37/500:ℝ)/((3^23:ℕ):ℝ)) (by positivity) ?_).trans_eq ?_
  · intro y hy
    have h := (hb y hy).1
    have hpos : 0 < (y:ℝ) := by exact_mod_cast (show 0<y by omega)
    rw [show -(463/500:ℝ)=(37/500:ℝ)-1 by norm_num,Real.rpow_sub_one hpos.ne']
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg y)
      (by exact_mod_cast (hs y hy).2.1.le : (y:ℝ) ≤ ((3^23:ℕ):ℝ)) (by norm_num :
        (0:ℝ)≤37/500)) hpos.le).trans ?_
    rw [div_le_div_iff₀ hpos (by positivity)]
    have hu : ((3^23:ℕ):ℝ) ≤ 3/2*(y:ℝ) := by
      have hh : ((2*3^22:ℕ):ℝ) ≤ y := by exact_mod_cast h
      push_cast at hh ⊢
      linarith only [hh]
    exact (mul_le_mul_of_nonneg_left hu (by positivity :
      0≤((3^23:ℕ):ℝ)^(37/500:ℝ))).trans_eq (by ring)
  · push_cast
    ring

#print axioms stripIncrement
#print axioms stripNegative

end
end CollatzLocal.Narrow.DensityRoute.Port.River
end
