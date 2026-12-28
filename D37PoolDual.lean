module
public import D37PoolDualRaw
public import D37PoolDefs

/-! Complete the square at one integer multiplier per band. The coefficient
of the square is positive at every modified position, so the bound also
holds outside the unit interval for the normalized amplitude. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open Finset _root_.CollatzLocal _root_.CollatzLocal.Five CollatzPosDens
open Hulls Tail NoiseRaw
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
set_option exponentiation.threshold 32000
variable {r i : ℕ}

theorem affine_square {A B x v t z w : ℝ} (hp : 0 < B * t - A*v^2)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : t * A * x^2 ≤ z*(B*t - A*v^2))
    (hw : 0 ≤ w) (p : ℝ) (h : 10^10*w ≤ x + v*p) :
    A*(10^10*w)^2 ≤ B*(z + t*p^2) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) ha).trans ?_
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (B*t-A*v^2) * (A*(x+v*p)^2) + (A*x*v-(B*t-A*v^2)*p)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = B * (t*A*x^2 + t*p^2*(B*t-A*v^2)) := by ring
    _ ≤ B * (z*(B*t-A*v^2) + t*p^2*(B*t-A*v^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)
    _ = _ := by ring

theorem affine_position {c q x v t z : ℕ} {w p C : ℝ}
    (hc : 0 < c) (hq : 0 < q)
    (hC : (500:ℝ)*q / ((c:ℝ)^2 * 2^80) ≤ C)
    (hp : 2^80 * c^2 * 10^9 * v^2 < ((10^10)^2*500*q)*t)
    (he : t * (2^80 * c^2 * 10^9) * x^2 ≤
      z * (((10^10)^2*500*q)*t - 2^80*c^2*10^9*v^2))
    (hw : 0 ≤ w) (h : 10^10*w ≤ (x:ℝ) + v*p) :
    w^2 / C ≤ (z + (t:ℝ)*p^2)/10^9 := by
  have hp' : (2:ℝ)^80 * (c:ℝ)^2 * 10^9 * (v:ℝ)^2 <
      ((10^10)^2*500*(q:ℝ))*(t:ℝ) := by exact_mod_cast hp
  have hr : (t:ℝ) * (2^80 * (c:ℝ)^2 * 10^9) * (x:ℝ)^2 ≤
      (z:ℝ) * (((10^10)^2*500*(q:ℝ))*(t:ℝ) - 2^80*(c:ℝ)^2*10^9*(v:ℝ)^2) := by
    have hz := (Nat.cast_le (α:=ℝ)).mpr he
    rw [Nat.cast_mul z, Nat.cast_sub hp.le] at hz
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hz
  have hs := affine_square (sub_pos.mpr hp') (by positivity) (by positivity) hr hw p h
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hC).trans ?_
  rw [div_div_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hs]

theorem pool_price (hr : r < 46) (l : NoiseRaw.Row) (i : ℕ)
    (ht : PoolDualRaw.charge l r i < 10^11)
    {w p : ℝ} (hw : 0 ≤ w)
    (h : 10^10*w ≤ (PoolRaw.U r (PremiumRaw.start r+1-i):ℝ) +
      PoolRaw.V r (PremiumRaw.start r+1-i)*p) :
    w^2 / diagonal (r+1) (line l) i ≤
      ((PoolDualRaw.charge l r i:ℝ)+(PoolDualRaw.dual r:ℝ)*p^2)/10^9 := by
  obtain ⟨_,_,_,hk,_⟩ := Premium.early_grid r hr
  have hpos : 0 < heightAt (r+1) := by unfold heightAt Fluctuation.rate; positivity
  let c := PremiumRaw.ceiling r
  let a := field 160 l.offsets i
  let b := weight l.slopes i
  let q := PremiumRaw.low l r i
  let d := PremiumRaw.start r + 1 - i
  let v := PoolRaw.V r d
  let x := PoolRaw.U r d
  let A := TwiceRaw.A r
  let B := TwiceRaw.B l r i
  let t := PoolDualRaw.dual r
  let z := PoolDualRaw.charge l r i
  let R := B*t-A*v^2
  have hc : 0 < c := (PremiumRaw.rates r hr).2.2.2
  have hr' : 0 < R := by
    by_contra! hzero
    have he : R = 0 := Nat.eq_zero_of_le_zero hzero
    have hz : z = 10^12 := ite_eq_left he
    change z < 10^11 at ht
    omega
  have hu : A*v^2 < B*t := Nat.sub_pos_iff_lt.mp hr'
  have hq : 0 < q := by
    by_contra! hq'
    have hz : q = 0 := Nat.eq_zero_of_le_zero hq'
    have hb : B = 0 := by change (10^10)^2*500*q = 0; rw [hz,mul_zero]
    rw [hb,zero_mul] at hu
    omega
  have ha : q = SlideRaw.low c a b := by
    simp only [q,a,b,PremiumRaw.low,field,weight,Nat.shiftRight_eq_div_pow,pow_mul,c]
  have ht' : heightAt (r+1) ≤ (c:ℝ)/1000 := by
    unfold heightAt Fluctuation.rate
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num),
      mul_comm _ (1000:ℝ),← mul_assoc]
    exact_mod_cast hk
  have hlow : (500:ℝ)*q / ((c:ℝ)^2 * 2^80) ≤ diagonal (r+1) (line l) i := by
    rw [ha]
    exact tally_floor hc a b hpos ht'
  have hz : t*A*x^2 < z*R := by
    rw [← Nat.div_lt_iff_lt_mul hr']
    change t*A*x^2/R < if R=0 then 10^12 else 1+t*A*x^2/R
    rw [ite_eq_right hr'.ne',Nat.add_comm 1]
    exact Nat.lt_succ_self _
  exact affine_position hc hq hlow hu hz.le hw h

#print axioms affine_square
#print axioms pool_price
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
