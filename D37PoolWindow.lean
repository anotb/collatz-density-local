module
public import D37PoolDefs
public import D37PoolPascal
import Mathlib.Algebra.BigOperators.Fin

/-! The terminal integer for an arrival date lies within eight units at scale 2^20 of the average over the eight windows. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Five _root_.CollatzLocal.Narrow.Slide
open _root_.CollatzLocal.PoolRaw
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000


variable {r t : ℕ}

theorem info : ∀ r < 20, PoolRaw.duration r=616+stop (r+1) ∧ ∀ k : Fin 8,
    whenAt k.val = (Calendar.first k).date ∧
    fromAt k.val = (Calendar.first k).low ∧
    (Calendar.first k).high=(Calendar.first k).low+89 ∧
    PoolRaw.duration r+400≤whenAt k.val ∧ lower r < fromAt k.val :=
  by decide +kernel

def part (r t : ℕ) (k : Fin 8) : ℝ :=
  ((∑ j ∈ counts r k, (span r t k).choose j : ℕ):ℝ) / 2^span r t k

theorem match_cut (hr : r<20) (ht : t<400) (k : Fin 8) :
    cut r k.val t = portion (span r t k) (∑ j ∈ counts r k, (span r t k).choose j) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (info r hr).2 k
  have he : minLen r k.val + (400-1-t) = span r t k := by
    unfold minLen span
    have := (info r hr).1
    omega
  have hc : counts r k = Icc (PoolRaw.left r k.val) (PoolRaw.left r k.val+89) := by
    have ho : offset r = lower r := rfl
    unfold counts PoolRaw.left
    rw [ho,h₂]
    congr 1
    omega
  rw [cut,cutoff,he,ways_eq,hc]

theorem cut_bound (hr : r<20) (ht : t<400) (k : Fin 8) :
    (cut r k.val t:ℝ) ≤ 2^17*part r t k ∧
    2^17*part r t k ≤ (cut r k.val t:ℝ)+1 := by
  rw [match_cut hr ht k,part,← mul_div_assoc]
  generalize span r t k = n
  generalize (∑ j ∈ counts r k, n.choose j) = z
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · exact_mod_cast (Nat.div_mul_le_self (2^17*z) (2^n))
  · have h : 2^17*z ≤ (portion n z+1)*2^n :=
      (Nat.lt_mul_div_succ _ (by positivity : 0 < 2^n)).le.trans_eq (Nat.mul_comm _ _)
    exact_mod_cast h

theorem clock_bounds (hr : r<20) (ht : t<400) :
    (PoolRaw.read (sheet r 8) t:ℝ) ≤ C * window r t ∧
    C * window r t ≤ (PoolRaw.read (sheet r 8) t:ℝ)+8 := by
  have hw : C * window r t = ∑ k : Fin 8, 2^17 * part r t k := by
    change (C:ℝ) * ((1/8) * ∑ k : Fin 8, part r t k) = _
    rw [← mul_sum,← mul_assoc,show (C:ℝ)*(1/8)=2^17 by norm_num [C]]
  have he : ∑ k : Fin 8, cut r k.val t = PoolRaw.read (sheet r 8) t := by
    rw [read_eq hr ht]
    exact Fin.sum_univ_eq_sum_range (fun j => cut r j t) 8
  rw [hw,← he,Nat.cast_sum]
  refine ⟨sum_le_sum fun k _ => (cut_bound hr ht k).1,?_⟩
  refine (sum_le_sum (s:=univ) fun k _ => (cut_bound hr ht k).2).trans_eq ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one]

#print axioms info
#print axioms match_cut
#print axioms cut_bound
#print axioms clock_bounds
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
