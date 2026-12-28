module
public import D37MeanClock

/-! The dot product recovers the indicated fair-binomial expectation. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Settle
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open Calendar.Digits
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 6000

theorem test_cash {j u : ℕ} (hj : 37 ≤ j) (hJ : j < 332)
    (hu : u = 311 ∨ u = 314) (hp : 0 < cash u j) :
    j ≤ 314 ∧ cash u j ≤ offered u j (616-stage j) := by
  have he := checked (j-37) (by omega)
  rw [Nat.add_sub_of_le hj,checkAt] at he
  have hs : stage j = tick j := by rw [stage,tick,Nat.log2_eq_log_two]
  rw [hs]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  rcases hu with rfl|rfl
  · exact he.1.resolve_left hp.ne'
  exact he.2.resolve_left hp.ne'

theorem partial_put (u t : ℕ) (ht : t ≤ 617) :
    put u t * radix^(617-t) = ∑ i ∈ range t, cost u i * radix^(616-i) := by
  induction t with
  | zero => simp [put]
  | succ t ih =>
    rw [put,add_mul,sum_range_succ, mul_assoc, ← pow_succ',
      show 617-(t+1)+1=617-t by omega,ih (by omega),
      show 617-(t+1)=616-t by omega]

theorem packed {u : ℕ} (hu : u ≤ 314) :
    put u 315 * radix^302 = Calendar.Digits.reverse radix 616 (cost u) := by
  refine (partial_put u 315 (by decide)).trans ?_
  apply sum_subset (range_mono (by decide : 315 ≤ 616+1))
  intro i _ hi
  rw [cost,ite_eq_right (by rw [mem_range] at hi; omega),zero_mul]

theorem count_eq (u j n : ℕ) (hu : u ≤ 314) (hn : n ≤ 468) (hj : j+n ≤ 616) :
    count u j n = ∑ v ∈ allWords n, cost u (j + ones v) := by
  have hd : ∀ v ∈ allWords n, j + ones v ≤ 616 := fun v hv =>
    (Nat.add_le_add_left ((ones_le_length v).trans_eq (mem_allWords.mp hv)) j).trans hj
  have hs : ∀ i ≤ 616, cost u i ≤ 2^48 := by
    intro i _
    rw [cost,score]
    split
    · exact (Nat.mod_lt _ (by positivity)).le
    exact Nat.zero_le _
  have hm : (allWords n).card*(616+1)*2^48 < radix := by
    rw [card_allWords]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<2) hn))) (by decide +kernel)
  have hh := Calendar.Digits.dot (by decide +kernel : 1 ≤ radix) hm hd (cost u) hs
  have hw : code radix (allWords n) (fun v => j+ones v) = radix^j*(radix+1)^n := by
    simp only [code,pow_add,← mul_sum,Calendar.Digits.bits]
  rw [hw,← packed hu] at hh
  exact hh

theorem approx (u i : ℕ) (hu : u ≤ 314) :
    (cost u i:ℝ)/2^48 ≤ trimPay 188 u (clock 616) i := by
  by_cases h : 188 ≤ i ∧ i ≤ u
  · rw [cost,trimPay,ite_eq_left h,ite_eq_left h]
    exact clock_price h.1 (h.2.trans hu)
  rw [cost,trimPay,ite_eq_right h,ite_eq_right h,Nat.cast_zero,zero_div]

theorem count_lower (u j n : ℕ) (hu : u ≤ 314) (hn : n ≤ 468) (hj : j+n ≤ 616) :
    ((count u j n / 2^(n+10) : ℕ):ℝ) / 2^38 ≤ bin (trimPay 188 u (clock 616)) n j := by
  let p := trimPay 188 u (clock 616)
  have hg : bin p n j = (∑ v ∈ allWords n, p (j+ones v))/2^n := by
    rw [bin,Kraw.sum_words_count n (fun k => p (j+k))]
  have h : ((count u j n / 2^(n+10) : ℕ):ℝ) * 2^(n+10) ≤ (count u j n:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (count u j n) (2^(n+10))
  refine le_trans (b:=((count u j n:ℝ)/2^48)/2^n) ?_ ?_
  · rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_add (2:ℝ)] at h
    linarith only [mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2^38)]
  rw [count_eq u j n hu hn hj, Nat.cast_sum, sum_div, hg]
  exact div_le_div_of_nonneg_right (sum_le_sum fun v _ => approx u _ hu) (by positivity)

#print axioms test_cash
#print axioms count_lower
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Settle
end
