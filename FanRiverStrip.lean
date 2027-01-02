module
public import FanRiverStripUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

def stripBelow (W : ℕ → ℝ) (S : Finset ℕ) (b : ℕ) :=
  ∑ y ∈ S.filter (fun y => y<b), (y:ℝ)^(-(463/500:ℝ))*W y

/-- In one interval the dyadic address gives k complete trit periods.
The upper endpoint bounds the denominator, the fixed floor bounds the numerator. -/
theorem stripTile (W : ℕ → ℝ) (hp : ∀ y, W (y+3^18)=W y) (hn : ∀ y, 0≤W y)
    (hz : ∀ y, y%3=0 → W y=0)
    (S : Finset ℕ)
    (hs : ∀ y : ℕ, Odd y → y%3≠0 → 3^23≤y → collatzAccel y<3^23 → y<2^500 → y∈S)
    (l r e k : ℕ)
    (he : 1≤e ∧ 3^23≤l ∧ l+2^e*(k*3^18)≤r ∧ 3*r≤2^e*3^23 ∧ r≤2^500) :
    stripBelow W S l + ((k:ℝ)*((3^18:ℕ):ℝ)/r)*
      (((3^23:ℕ):ℝ)^(37/500:ℝ)*((∑ y ∈ range (3^18), W y)/((3^18:ℕ):ℝ)))
      ≤ stripBelow W S r := by
  obtain ⟨he,hl,hkr,her,hr⟩ := he
  have hlr : l≤r := by omega
  have hrp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  let A := stripClass l e (Source.Ray.root e) k (3^18)
  let B := A.filter (fun y => y%3≠0)
  have bounds (y : ℕ) (hy : y ∈ A) : l≤y ∧ y<r := by
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    exact ⟨(mem_Ico.mp hy).1,(mem_Ico.mp hy).2.trans_le hkr⟩
  have hb : B ⊆ (S.filter (fun y => y<r)).filter (fun y => ¬y<l) := by
    intro y hy
    obtain ⟨hy,hunit⟩ := mem_filter.mp hy
    obtain ⟨hlo,hhi⟩ := bounds y hy
    have hgate := (Source.Ray.congr_gate e y).mpr (mem_filter.mp hy).2
    have hv : e≤Source.Ray.valuation y :=
      (Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1)
        (by omega : 3*y+1≠0)).mp hgate
    have ho := (Source.Ray.isOdd _).mp (he.trans hv)
    have hu : collatzAccel y<3^23 := by
      by_contra! hf
      have ht := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hv) hf
      rw [show 2^(Source.Ray.valuation y)*collatzAccel y=3*y+1 from
        two_pow_mul_collatzAccel _] at ht
      omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs y ho hunit (hl.trans hlo) hu
      (hhi.trans_le hr),hhi⟩,not_lt_of_ge hlo⟩
  have hw : (∑ y ∈ B, W y) = (k:ℝ)*(∑ i ∈ range (3^18), W i) := by
    have ha : (∑ y ∈ B, W y) = ∑ y ∈ A, W y := by
      apply sum_subset (filter_subset _ _)
      intro y hy h
      exact hz y (by by_contra hu;exact h (mem_filter.mpr ⟨hy,hu⟩))
    exact ha.trans (stripClass_sum (by exact Nat.odd_iff.mpr (by decide))
      l e (Source.Ray.root e) k W hp)
  have hsplit : (S.filter (fun y => y<r)).filter (fun y => y<l)=S.filter (fun y => y<l) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le hlr⟩,h.2⟩⟩
  unfold stripBelow
  rw [← sum_filter_add_sum_filter_not (S.filter (fun y => y<r)) (fun y => y<l),hsplit]
  apply add_le_add_right
  calc
    _ = ∑ y ∈ B, (((3^23:ℕ):ℝ)^(37/500:ℝ)/r)*W y := by
      rw [← mul_sum,hw]
      field_simp
    _ ≤ ∑ y ∈ B, (y:ℝ)^(-(463/500:ℝ))*W y := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hlo,hhi⟩ := bounds y (mem_filter.mp hy).1
      have hyp : 0<(y:ℝ) := by exact_mod_cast (show 0<y by omega)
      apply mul_le_mul_of_nonneg_right _ (hn _)
      rw [show -(463/500:ℝ)=(37/500:ℝ)-1 by norm_num,Real.rpow_sub_one hyp.ne']
      exact div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hl.trans hlo) (by norm_num)) hyp (by exact_mod_cast hhi.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hb fun y _ _ =>
      mul_nonneg (by positivity) (hn _)

/- Three pieces of [L,4L/3), then three pieces each of [2^(e−1)L/3,2^e L/3)
for e from 3 to 8. The cumulative function F keeps the pieces disjoint. -/
set_option maxHeartbeats 2100000 in
private theorem stripLedger (F : ℕ → ℝ) (X : ℝ)
    (tile : ∀ l r e k : ℕ,
      (1≤e ∧ 3^23≤l ∧ l+2^e*(k*3^18)≤r ∧ 3*r≤2^e*3^23 ∧ r≤2^500) →
      F l + ((k:ℝ)*((3^18:ℕ):ℝ)/r)*X ≤ F r)
    (hlo : 0 ≤ F 94143178827) :
    157447/760320*X ≤ F 8033551259904 := by
  have t0 := tile 94143178827 104603532030 2 6 (by decide +kernel)
  have t1 := tile 104603532030 115063885233 2 6 (by decide +kernel)
  have t2 := tile 115063885233 125524238436 2 6 (by decide +kernel)
  have t3 := tile 125524238436 167365651248 3 13 (by decide +kernel)
  have t4 := tile 167365651248 209207064060 3 13 (by decide +kernel)
  have t5 := tile 209207064060 251048476872 3 13 (by decide +kernel)
  have t6 := tile 251048476872 334731302496 4 13 (by decide +kernel)
  have t7 := tile 334731302496 418414128120 4 13 (by decide +kernel)
  have t8 := tile 418414128120 502096953744 4 13 (by decide +kernel)
  have t9 := tile 502096953744 669462604992 5 13 (by decide +kernel)
  have t10 := tile 669462604992 836828256240 5 13 (by decide +kernel)
  have t11 := tile 836828256240 1004193907488 5 13 (by decide +kernel)
  have t12 := tile 1004193907488 1338925209984 6 13 (by decide +kernel)
  have t13 := tile 1338925209984 1673656512480 6 13 (by decide +kernel)
  have t14 := tile 1673656512480 2008387814976 6 13 (by decide +kernel)
  have t15 := tile 2008387814976 2677850419968 7 13 (by decide +kernel)
  have t16 := tile 2677850419968 3347313024960 7 13 (by decide +kernel)
  have t17 := tile 3347313024960 4016775629952 7 13 (by decide +kernel)
  have t18 := tile 4016775629952 5355700839936 8 13 (by decide +kernel)
  have t19 := tile 5355700839936 6694626049920 8 13 (by decide +kernel)
  have t20 := tile 6694626049920 8033551259904 8 13 (by decide +kernel)
  push_cast at *
  linarith only [hlo,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]

theorem stripOpening (W : ℕ → ℝ) (hp : ∀ y, W (y+3^18)=W y) (hn : ∀ y, 0≤W y)
    (hz : ∀ y, y%3=0 → W y=0)
    (S : Finset ℕ)
    (hs : ∀ y : ℕ, Odd y → y%3≠0 → 3^23≤y → collatzAccel y<3^23 → y<2^500 → y∈S) :
    157447/760320*((3^23:ℕ):ℝ)^(37/500:ℝ)*((∑ y ∈ range (3^18), W y)/((3^18:ℕ):ℝ))
      ≤ ∑ y ∈ S, (y:ℝ)^(-(463/500:ℝ))*W y := by
  rw [mul_assoc]
  refine (stripLedger (stripBelow W S) _ (stripTile W hp hn hz S hs) ?_).trans ?_
  · exact sum_nonneg fun y _ => mul_nonneg (by positivity) (hn y)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun y _ _ => mul_nonneg (by positivity) (hn y)

#print axioms stripOpening

end
end CollatzLocal.Narrow.DensityRoute.Port.River
end
