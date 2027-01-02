module
public import FanRiverCost
public import FanRiverWide
public import FanRiverWideDirect
public import FanRiverFast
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

def Good (T R y : ℕ) : Prop := 2^T ≤ y ∧ y < 2^(T+4) ∧ Odd y ∧ y%3 ≠ 0 ∧
  ∃ i ≤ R, collatzAccel^[i] y = 1
def stock (T R : ℕ) := (range (2^(T+4))).filter (Good T R)
def Small : Prop := ∀ z : ℕ, Odd z → z < 3^23 → ∃ i ≤ 2529, collatzAccel^[i] z = 1
def Warm : Prop := ∃ w, Secondary.Growth.Support w

variable {T M X W F R n y : ℕ}

theorem stock_le {A : Finset ℕ} (ha : ∀ x ∈ A, Good T n x) (hn : n ≤ R) :
    A.card ≤ (stock T R).card := by
  apply card_le_card
  intro y hy
  obtain ⟨hl,hu,ho,hv,i,hi,he⟩ := ha y hy
  exact mem_filter.mpr ⟨mem_range.mpr hu,hl,hu,ho,hv,i,hi.trans hn,he⟩

theorem stock_good (h : y ∈ stock T R) : Good T R y := (mem_filter.mp h).2

theorem octave_pow {u : ℝ} (hu : u ≤ 0) (hy : 2^n ≤ y) :
    (y:ℝ)^u ≤ e (u*n) := by
  have hp : 0 < (2:ℝ)^n := by positivity
  have hl : (2:ℝ)^n ≤ (y:ℝ) := by exact_mod_cast hy
  refine (Real.rpow_le_rpow_of_nonpos hp hl hu).trans_eq ?_
  rw [← e_nat,mul_comm]
  exact (Real.rpow_mul (by norm_num : (0:ℝ)≤2) _ _).symm

theorem root_bound (s : Warm) (l : Small) (hX : 40≤X) (hT : X<T)
    (hW : 241*(T-X+6) ≤ 100*W) (hr : 2530+M+W≤R) :
    (∑ y ∈ range (roofAt T), rootPrice T M X y)
      ≤ (stock T R).card * e (11-115/127*T-speed*M-(exponent-115/127)*X) := by
  let A := (range (roofAt T)).filter (Root T M X)
  have ha (x : ℕ) (hx : x∈A) : Root T M X x := (mem_filter.mp hx).2
  have hw := Wide.grow_of_support (roots:=A) (M:=M) s hX hT hW
  have hh (x : ℕ) (hx : x∈A) : Odd x ∧ x%3≠0 ∧ 2^X≤x ∧ x<2^T ∧
      ∃ n ≤ M+1, collatzAccel^[n] x < 3^23 ∧
        ∀ i, 0 < i → i < n → collatzAccel^[i] x ∉ A := by
    obtain ⟨a,hb,hu⟩ := ha x hx
    refine ⟨a.odd,a.unit,hb,hu,M+1,le_rfl,a.finish,?_⟩
    intro i hi hi' he
    have h := (a.prefix (show i ≤ M by omega)).1.unique (ha _ he).1
    omega
  obtain ⟨S,hs,hc⟩ := hw hh l
  have hstock := stock_le (T:=T) (n:=2530+M+W) hs hr
  let d : ℝ := -(exponent-115/127)
  have h₀ : d ≤ 0 := by norm_num [d,exponent]
  have ht (x : ℕ) (hx : x ∈ A) :
      rate x ≤ e (d*X)*(x:ℝ)^(-(115/127:ℝ)) := by
    have hp : 0<(x:ℝ) := by exact_mod_cast (ha x hx).1.odd.pos
    rw [rate,show -exponent=d+ -(115/127:ℝ) by unfold d;ring,Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right (octave_pow h₀ (ha x hx).2.1) (by positivity)

  have hm := mul_le_mul_of_nonneg_right
    (show (S.card:ℝ) ≤ (stock T R).card by exact_mod_cast hstock) (e_pos (11-115/127*T)).le
  have hsum : (∑ x ∈ A, (x:ℝ)^(-(115/127:ℝ))) ≤
      (stock T R).card * e (11-115/127*T) := hc.trans hm
  unfold rootPrice
  rw [← sum_filter,← mul_sum]
  have hb := sum_le_sum ht
  rw [← mul_sum] at hb
  refine (mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_left hsum (e_pos _).le)) (wave_bounds M).1).trans_eq ?_
  rw [wave,show 11-115/127*(T:ℝ)-speed*M-(exponent-115/127)*X =
    -(speed*M)+(d*X+(11-115/127*T)) by unfold d;ring,e_add,e_add]
  ring

theorem top_props (ht : 500 ≤ T) (a : Top T M y) :
    Step y ∧ collatzAccel y < 2^T := by
  have hp := a.2.2
  have hh : 2^500 ≤ y := (Nat.pow_le_pow_right (by decide) ht).trans hp
  have he : ∃ n, Arrive T n y := ⟨_,a.1⟩
  obtain ⟨n,h⟩ := he
  cases h with
  | start _ _ _ _ hi => exact ((not_lt_of_ge hh) hi).elim
  | child _ _ h s => exact ⟨s,h⟩

theorem top_age (l : Small) (hr : 2530+M ≤ R) (a : Top T M y) :
    ∃ i ≤ R, collatzAccel^[i] y = 1 := by
  obtain ⟨i,hi,he⟩ := l _ (odd_iter a.1.odd _) a.1.finish
  have hm := a.2.1
  exact ⟨i+(age T y+1),by omega,by rw [Function.iterate_add_apply,he]⟩

theorem top_bound (w : Duration.Profile) (l : Small) (ht : 500 ≤ T)
    (hF : F≤100000) (he : 100*F+20000≤89*T) (hr : 2530+M ≤ R) :
    (∑ y ∈ range (roofAt T), topPrice T M y) ≤
      1/2^35 + (stock T R).card * e (6-exponent*T-speed*F) := by
  let A := (range (roofAt T)).filter (Top T M)
  let H := fun y => age T y < F
  let f := fun y => wave (age T y)*rate y
  have ha (y : ℕ) (hy : y∈A) : Top T M y := (mem_filter.mp hy).2
  have early : (∑ y ∈ A.filter H, f y) ≤ 1/2^35 := by
    refine le_trans (b:=∑ y ∈ A.filter H, rate y) ?_ (fastSlice w ht hF he _ ?_)
    · exact sum_le_sum fun y _ => mul_le_of_le_one_left (rate_nn _) (wave_bounds _).2
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    obtain ⟨a,_,hl⟩ := ha y h₁
    refine ⟨a.odd,a.unit,hl,mem_range.mp (mem_filter.mp h₁).1,
      age T y+1,h₂,a.finish,?_⟩
    intro i hi
    refine le_trans (show (3:ℕ)^22≤3^23 by decide) ?_
    cases i with
    | zero =>
      exact (show (3:ℕ)^23≤2^500 by decide).trans
        ((Nat.pow_le_pow_right (by decide) ht).trans hl)
    | succ j => exact (a.prefix (show j+1 ≤ age T y by omega)).2 (by omega)

  let B := A.filter (fun y => ¬ H y)
  have hb (y : ℕ) (hy : y∈B) :
      2^T ≤ y ∧ Odd y ∧ y%3≠0 ∧ Ray.valuation y≤42 ∧
      collatzAccel y < 2^T ∧ ∃ i ≤ R, collatzAccel^[i] y = 1 := by
    have h := ha y (mem_filter.mp hy).1
    obtain ⟨hs,hp⟩ := top_props ht h
    exact ⟨h.2.2,h.1.odd,h.1.unit,hs.2.2,hp,top_age l hr h⟩
  obtain ⟨S,hs,hc⟩ := Wide.shrink hb
  have hh : B.card ≤ 64*(stock T R).card :=
    hc.trans (Nat.mul_le_mul (by decide) (stock_le (T:=T) (n:=R) hs le_rfl))
  have hi : (B.card:ℝ) ≤ e 6*(stock T R).card := by
    rw [show e 6 = 64 by have h := e_nat 6; norm_num at h; exact h]
    exact_mod_cast hh
  have hb' (y : ℕ) (hy : y∈B) : f y ≤ e (-exponent*T-speed*F) := by
    have hm : F ≤ age T y := le_of_not_gt (mem_filter.mp hy).2
    have hz : -(speed*age T y) ≤ -(speed*F) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by norm_num [speed]))
    rw [show -exponent*(T:ℝ)-speed*F = -(speed*F)+ -exponent*T by ring,e_add]
    exact mul_le_mul (e_mono hz) (octave_pow (by norm_num [exponent] : -exponent≤0) (hb _ hy).1)
      (rate_nn y) (e_pos _).le
  unfold topPrice
  have eq : (∑ y ∈ A.filter H, f y) + (∑ y ∈ B, f y) = ∑ y ∈ A, f y :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← sum_filter]
  refine le_trans (le_of_eq eq.symm) ?_
  refine add_le_add early ?_
  have hsum := sum_le_sum hb'
  rw [sum_const,nsmul_eq_mul] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right hi (e_pos _).le).trans_eq ?_)
  rw [show 6-exponent*(T:ℝ)-speed*F = 6+(-exponent*T-speed*F) by ring,e_add]
  ring

#print axioms root_bound
#print axioms top_bound
end
end CollatzLocal.Narrow.DensityRoute.Port.River
end
