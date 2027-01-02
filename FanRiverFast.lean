module
public import D37SourceDuration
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

open Source

/- Trade the extra .024 in the early profile against the upper height.
A single date costs at most 2^(-53), with room for 2^18 dates. -/
private theorem fastAt {T n : ℕ} (w : Duration.Profile) (hT : 500 ≤ T)
    (he : 100*n+20000 ≤ 89*T) (S : Finset ℕ)
    (H : Duration.History T 48 n S) (hhi : ∀ y ∈ S, y < 2^(T+41)) :
    (∑ y ∈ S, (y:ℝ)^(-(463/500:ℝ))) ≤ e (-53) := by
  have h : (∑ y ∈ S, (y:ℝ)^(-(463/500:ℝ))) ≤
      e (((T:ℝ)+41)*0.024) * (∑ y ∈ S, (y:ℝ)^(-0.950:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    have hyp := (e_pos _).trans_le (H.high y hy)
    have hyr : (y:ℝ) ≤ e ((T:ℝ)+41) := by
      rw [show (T:ℝ)+41=((T+41:ℕ):ℝ) by norm_num,e_nat]
      exact_mod_cast (hhi y hy).le
    have hx : (y:ℝ)^(0.024:ℝ) ≤ e (((T:ℝ)+41)*0.024) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg y) hyr (by norm_num : (0:ℝ)≤0.024)).trans_eq ?_
      exact (Real.rpow_mul (by norm_num : (0:ℝ)≤2) _ _).symm
    rw [show -(463/500:ℝ)=0.024 + -0.950 by norm_num,Real.rpow_add hyp]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left (w.early H (Nat.cast_nonneg _))
    (e_pos _).le).trans ?_)
  rw [← e_add]
  have htr : 500 ≤ (T:ℝ) := by exact_mod_cast hT
  have her : 100*(n:ℝ)+20000 ≤ 89*T := by exact_mod_cast he
  exact e_mono (by linarith only [htr,her])

theorem fastSlice {T F : ℕ} (w : Source.Duration.Profile) (hT : 500 ≤ T)
    (hF : F ≤ 100000) (he : 100*F+20000 ≤ 89*T)
    (S : Finset ℕ) (hs : ∀ y ∈ S, Odd y ∧ y%3≠0 ∧ 2^T ≤ y ∧ y < 2^(T+41) ∧
      ∃ n ≤ F, collatzAccel^[n] y < 3^23 ∧ ∀ i < n, 3^22 ≤ collatzAccel^[i] y) :
    (∑ y ∈ S, (y:ℝ)^(-(463/500:ℝ))) ≤ 1/2^35 := by
  let P (n y : ℕ) := collatzAccel^[n] y < 3^23 ∧ ∀ i < n, 3^22 ≤ collatzAccel^[i] y
  have h48 : ((3^23:ℕ):ℝ) ≤ e 48 := by
    have h := e_nat 48
    norm_num at h ⊢
    linarith only [h]
  have hb (n : ℕ) (hn : n ∈ range (F+1)) :
      (∑ y ∈ S.filter (P n), (y:ℝ)^(-(463/500:ℝ))) ≤ e (-53) := by
    have hn' := mem_range.mp hn
    apply fastAt w hT (by omega : 100*n+20000≤89*T) _ _
      (fun y hy => (hs _ (mem_filter.mp hy).1).2.2.2.1)
    constructor
    · exact fun y hy => (hs _ (mem_filter.mp hy).1).1
    · exact fun y hy => (hs _ (mem_filter.mp hy).1).2.1
    · intro y hy
      rw [e_nat]
      exact_mod_cast (hs _ (mem_filter.mp hy).1).2.2.1
    · exact fun y hy => (mem_filter.mp hy).2.2
    · intro y hy
      exact le_trans (by exact_mod_cast (mem_filter.mp hy).2.1.le) h48
  calc
    _ ≤ ∑ n ∈ range (F+1), ∑ y ∈ S.filter (P n), (y:ℝ)^(-(463/500:ℝ)) := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro y hy
      obtain ⟨n,hn,hny⟩ := (hs _ hy).2.2.2.2
      have hp : P n y := hny
      refine le_trans ?_ (single_le_sum
        (f:=fun j => if P j y then (y:ℝ)^(-(463/500:ℝ)) else 0)
        (fun j _ => by split <;> positivity) (mem_range.mpr (Nat.lt_succ_of_le hn)))
      rw [ite_eq_left hp]
    _ ≤ ∑ _n ∈ range (F+1), e (-53) := sum_le_sum hb
    _ ≤ e (18:ℕ)*e (-53) := by
      rw [sum_const,card_range,nsmul_eq_mul,e_nat]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show F+1 ≤ (2:ℕ)^18 by omega)) (e_pos _).le
    _ = 1/2^35 := by
      rw [← e_add,show ((18:ℕ):ℝ)+ -53= -((35:ℕ):ℝ) by norm_num,e_neg,e_nat,one_div]

#print axioms fastSlice

end
end CollatzLocal.Narrow.DensityRoute.Port.River
end
