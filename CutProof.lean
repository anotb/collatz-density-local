module
public import CutShape
public import FinalScale

/-!
# A separate choice of the evaluation depth in each subtree

The monotone upper iteration is valid at every depth. A stopping
decision can only lower the evaluator, and arbitrary deeper plans
can therefore be replaced by a short certificate.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Prune
open Improve Close

set_option maxHeartbeats 1400000

variable {m n d c y k : ℕ} {p : Prices m n} {v w : ℕ → ℕ → ℕ}

private theorem floor (lo : Below v w) (law : Below w (raisePrice p w)) (d : ℕ) :
    Below v (pricesAfter p w d) := by
  induction d with
  | zero => exact lo
  | succ d ih =>
    intro c y hc
    exact (ih c y hc).trans (raise_closed law d c y hc)

theorem read_le (lo : Below v w) (law : Below w (raisePrice p w)) (d q : ℕ) :
    Below (read p v d q) (pricesAfter p w d) := by
  induction d generalizing q with
  | zero => exact lo
  | succ d ih =>
    intro c y hc
    rw [read]
    by_cases stop : q = 0
    · rw [ite_eq_left stop]
      exact floor lo law (d+1) c y hc
    rw [ite_eq_right stop,pricesAfter]
    exact raise_mono (v:=fun i z => read p v d (branch q y z) i z)
      (fun i z hi => ih _ i z hi) c y hc

theorem Pocket.bound (a : Pocket p v d c y k) (lo : Below v w)
    (law : Below w (raisePrice p w)) : k ≤ pricesAfter p w d c y := by
  induction a with
  | pay hc h => exact h.trans (read_le lo law _ _ _ _ hc)
  | @merge d c y L R K h _ _ _ top one two =>
    rw [pricesAfter,raisePrice]
    refine le_min h.1 ((Nat.le_div_iff_mul_le (by decide)).mpr ?_)
    rw [Nat.mul_comm]
    apply h.2.trans
    unfold joinCost bill
    refine Nat.add_le_add (Nat.mul_le_mul_left _ top) ?_
    split
    · exact le_rfl
    rename_i hc
    split
    · rename_i hy
      exact Nat.mul_le_mul_left _ (one hc hy)
    split
    · rename_i hy
      exact Nat.mul_le_mul_left _ (two hc hy)
    exact le_rfl

theorem offer (upper : ∀ c z : ℕ, c ≤ 13 → w c z ≤ 134217727)
    (rows : ∀ c z : ℕ, c ≤ 13 → row p w c z) (lo : Below v w)
    (a : Pocket p v d 1 5 k) : Proof p k := by
  have base := to_advance upper rows
  have law : Below w (raisePrice p w) := by
    intro c z hc
    exact (base c z hc).trans (min_le_min_left _ (Nat.div_le_div_right (bill_ge p w c z)))
  exact exact_offer (t:=d) (v:=w) upper rows (fun _ _ _ => le_rfl) (a.bound lo law)

#print axioms read_le
#print axioms Pocket.bound
#print axioms offer
end CollatzLocal.Narrow.RangePlus.Prune
end
