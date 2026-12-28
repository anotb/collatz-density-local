module
public import D37SlopeDualRaw
public import D37PoolDual

/-! Complete the square at one integer multiplier per position. The coefficient
of the square is positive at every modified position, so the bound also
holds outside the unit interval for the normalized amplitude. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Slope
open Finset _root_.CollatzLocal _root_.CollatzLocal.Five CollatzPosDens
open Hulls Tail NoiseRaw
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
set_option exponentiation.threshold 32000
variable {r i : ℕ}

theorem slope_price (hr : r < 46) (l : NoiseRaw.Row) (i : ℕ)
    (ht : SlopeDualRaw.charge l r i < 10^11)
    {w p : ℝ} (hw : 0 ≤ w)
    (h : 10^10*w ≤ (PoolRaw.U r (PremiumRaw.start r+1-i):ℝ) +
      PoolRaw.V r (PremiumRaw.start r+1-i)*p) :
    w^2 / diagonal (r+1) (line l) i ≤
      ((SlopeDualRaw.charge l r i:ℝ)+(SlopeRaw.t r (PremiumRaw.start r+1-i):ℝ)*p^2)/10^9 := by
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
  let t := SlopeRaw.t r d
  let z := SlopeDualRaw.charge l r i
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
  exact Pool.affine_position hc hq hlow hu hz.le hw h

#print axioms slope_price
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Slope
end
