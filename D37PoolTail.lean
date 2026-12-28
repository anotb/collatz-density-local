module
public import D37PoolBasic
public import D37PoolDefs
public import D37PoolBin

/-! Exact binomial coefficients for the first arrival and the surviving
mass. Integer rounding occurs before the multiplication by the excess. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open Finset _root_.CollatzLocal _root_.CollatzLocal.PoolRaw
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 70000

namespace TailPay

theorem time_eq {n j : ℕ} (hn : j ≤ n) (c b g h : ℕ) :
    timeCost j c b g n (n.choose j) h =
      ∑ i ∈ range h, term (n+i) c b g ((n+i).choose j) := by
  induction h generalizing n with
  | zero => simp [timeCost]
  | succ h ih =>
    rw [timeCost,next_eq hn,ih (by omega),sum_range_succ',Nat.add_zero,
      add_comm (term n c b g (n.choose j))]
    refine congrArg (· + term n c b g (n.choose j)) (sum_congr rfl fun i _ => ?_)
    rw [show n+1+i = n+(i+1) by omega]

theorem ceiling (x n : ℕ) :
    (x:ℝ)/2^n ≤ (up (L*x) (2^n):ℝ)/L := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast (by decide : 0 < L)
  have he : L*x ≤ up (L*x) (2^n) * 2^n :=
    (Nat.lt_mul_div_succ (L*x) (Nat.two_pow_pos n)).le.trans_eq (Nat.mul_comm _ _)
  rw [div_le_div_iff₀ (by positivity) hp,mul_comm (x:ℝ)]
  exact_mod_cast he

theorem arrivals {j N : ℕ} (hj : j ≤ N) (c b g : ℕ) :
    (∑ t ∈ range N, ((t.choose j:ℝ)/2^(t+1)) * ((excess c b (PoolRaw.read g t):ℝ)/C)) ≤
    (timeCost j c b g j 1 (N-j):ℝ) / (L*(C:ℝ)) := by
  let f := fun t : ℕ => ((t.choose j:ℝ)/2^(t+1)) * ((excess c b (PoolRaw.read g t):ℝ)/C)
  have hz : ∑ t ∈ range j, f t = 0 := by
    refine sum_eq_zero fun t ht => ?_
    unfold f
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp ht),Nat.cast_zero,zero_div,zero_mul]
  have hs := sum_range_add f j (N-j)
  rw [Nat.add_sub_of_le hj,hz,zero_add] at hs
  have hm := time_eq (le_refl j) c b g (N-j)
  rw [Nat.choose_self] at hm
  change (∑ t ∈ range N, f t) ≤ _
  rw [hs,hm,Nat.cast_sum,Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  unfold f
  refine (mul_le_mul_of_nonneg_right (ceiling ((j+i).choose j) (j+i+1)) (by positivity)).trans_eq ?_
  rw [div_mul_div_comm,term,Nat.cast_mul]

theorem survivors (N h : ℕ) :
    2*(∑ i ∈ range h, (N.choose i:ℝ)/2^N) ≤
      (↑(2*C*up (L*across N 0 1 h) (2^N)) : ℝ) / (L*(C:ℝ)) := by
  have he := across_eq N 0 h
  simp only [Nat.choose_zero_right,zero_add] at he
  rw [← Finset.sum_div,← Nat.cast_sum,← he]
  refine (mul_le_mul_of_nonneg_left (ceiling (across N 0 1 h) N)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  have hc : 0 < (C:ℝ) := by exact_mod_cast (by decide : 0 < C)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,mul_comm (L:ℝ),
    mul_comm (2:ℝ) (C:ℝ),mul_assoc,mul_div_mul_left _ _ hc.ne']

end TailPay

theorem pay {j : ℕ} (hj : j<400) (c b g : ℕ) :
    stopped (j+1) (fun t => (excess c b (PoolRaw.read g t):ℝ)/C) ≤
      (payment j c b g:ℝ) / (L*(C:ℝ)) := by
  rw [stopped,Nat.add_sub_cancel,payment,Nat.cast_add,add_div]
  exact add_le_add (TailPay.arrivals hj.le c b g) (TailPay.survivors 400 (j+1))

#print axioms TailPay.time_eq
#print axioms TailPay.arrivals
#print axioms TailPay.survivors
#print axioms pay
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
