module

public import ScoreTerminal

/-!
# Exact probability of the first two clock windows

An arrival time T at the first window has an incoming probability
summed over the 136 possible start times. Its outgoing probability is
the chance of landing in the second window. Both use a common integer
scale. The binomial recurrence avoids a large double sum in the kernel.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Joint

open Finset

def next (r n c : ℕ) : ℕ :=
  if n+1 = r then 1 else c * (n+1) / (n+1-r)

def bank (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (if r = 0 then 1 else 0,0)
  | n+1 =>
    let b := bank r n
    (next r n b.1, b.2 + b.1 * 2 ^ (448 - (n+1)))

def count (r n : ℕ) := (bank r n).2

def via (T : ℕ) : ℕ :=
  (count 111 (T-4088) - count 111 (T-4224)) *
  (count 119 (4732-T) - count 119 (4516-T))

def cumulative : ℕ → ℕ
  | 0 => 0
  | n+1 => cumulative n + via (4295+n)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem checked :
    376000 * (136 * 2^896) ≤ 638575 * 2^896 + 376000 * cumulative 175 := by
  decide +kernel

private theorem next_choose (r n : ℕ) : next r n (n.choose r) = (n+1).choose r := by
  rw [next]
  split
  · rename_i he
    rw [he,Nat.choose_self]
  rw [Nat.choose_mul_succ_eq]
  rcases lt_or_ge (n+1) r with h | h
  · rw [Nat.choose_eq_zero_of_lt h,zero_mul,Nat.zero_div]
  exact Nat.mul_div_cancel _ (by omega)

theorem row (r n : ℕ) : (bank r n).1 = n.choose r := by
  induction n with
  | zero => cases r <;> simp [bank]
  | succ n ih =>
    rw [bank]
    exact (congrArg (next r n) ih).trans (next_choose _ _)

theorem count_step (r n : ℕ) :
    count r (n+1) = count r n + n.choose r * 2 ^ (448 - (n+1)) := by
  rw [count,count,bank]
  simp only [row]

theorem cumulative_eq (n : ℕ) : cumulative n = ∑ T ∈ Icc 4295 (4294+n), via T := by
  induction n with
  | zero => simp [cumulative]
  | succ n ih =>
    rw [cumulative,ih,show 4294+n.succ = 4295+n by omega,
      show Icc 4295 (4295+n) = insert (4295+n) (Icc 4295 (4294+n)) by
        ext T;rw [mem_Icc,mem_insert,mem_Icc]; omega,
      sum_insert (by simp only [mem_Icc];omega),add_comm]

#print axioms checked
#print axioms count_step
#print axioms cumulative_eq

end CollatzLocal.Narrow.Fourth.Joint
end
