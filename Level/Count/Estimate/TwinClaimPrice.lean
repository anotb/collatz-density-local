module

public import Level.Count.Estimate.TwinClaim

/-!
# A packed scalar product at a known lower conductor

Weights are upper bounds in units of one millionth. Reversing them
places the full scalar product in the middle coefficient of one product.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open ArcInteger Column Diagonal Finset CollatzPosDens Twin
open PowerLocal (C K)
open PowerGuard (weights Trial)

set_option maxRecDepth 4096

def digits (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => weights s n + B * digits s n

theorem digits_eq (s n : ℕ) : digits s n = vec B n (reverse n (weights s)) := by
  induction n with
  | zero => simp [digits,vec]
  | succ n ih =>
    rw [digits,ih,vec_head]
    have h₀ : reverse (n+1) (weights s) 0 = weights s n := by
      rw [reverse,Nat.add_sub_cancel,Nat.sub_zero]
    have h₁ : (fun i => reverse (n+1) (weights s) (i+1)) = reverse n (weights s) := by
      funext i
      simp only [reverse, Nat.add_sub_cancel,show n-(i+1) = n-1-i by omega]
    rw [h₀,h₁]

def test (n δ k : ℕ) (a : Ticket) : Bool :=
  decide (1000 * finalPrice n a (digits k 295) ≤ δ * (2^50 * K))

variable {Z : Row} {n t j i l u h b r δ k s : ℕ} {a : ℤ} {β : ℝ} {neg : Bool}

theorem bill_le (hz : Trace.Bound n Z) (hn : n ≤ 294) (l k : ℕ) :
    TwinClaim.bill Z l n (weights k) (weights k) ≤
      finalPrice n (ticket Z l n) (digits k 295) := by
  let f (i : ℕ) := if i < n+1 then total Z l n i else 0
  have hf (i : ℕ) : f i ≤ 295*2^53 := by
    unfold f
    split
    · exact total_cap hz hn l _
    exact Nat.zero_le _
  have hc : ∀ i < 295, ∀ j < 295, f i * weights k j ≤ 295*2^53*2^40 :=
    fun i _ j _ => Nat.mul_le_mul (hf i) (show weights k j < 2 ^ 40 from
      Nat.mod_lt _ (by decide : 0 < 2 ^ 40)).le
  rw [finalPrice,digits_eq,close_eq hz hn, pad_eq (by omega : n+1 ≤ 295)]
  change _ ≤ dot B 295 (vec B 295 f) _
  rw [dot_eq (by decide) hc (by decide +kernel)]
  refine le_trans ?_ (sum_le_sum_of_subset (f := fun j => f j * weights k j)
    (range_mono (by omega : n+1 ≤ 295)))
  rw [TwinClaim.bill, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [show f j = total Z l n j from if_pos (mem_range.mp hj), total, add_mul]

theorem budget (e : Trial s u a β) (hk : 22 ≤ k) (hc : k ≤ s) (t j : ℕ) :
    ‖future 1 (-(2 ^ u * (a : ResidueGroup s))) t j‖ ≤
      (weights k j : ℝ) / K * C s * β :=
  (e.future t j).trans (mul_le_mul_of_nonneg_right
    (PowerGuard.weight_bound hk hc e.high) e.budget.pos.le)

theorem apply_test (e : Trial s u a β) (hk : 22 ≤ k) (hc : k ≤ s)
    (hf : LiftCycle.Fits h neg r b) (hb : (2 : ℤ) ^ h ∣ a + b * 3 ^ s)
    (ha : |(2:ℝ)^u * a / 3^s - Trace.centre i l| ≤ 1 / (2:ℝ)^(l+1))
    (hu : n ≤ u+h) (hn : n ≤ 294)
    (ht : test n δ k (ticket (Trace.rotation i l u neg r) l n) = true) :
    ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ ≤ (δ:ℝ)/1000 * C s * β := by
  apply sound hu (by decide : 0 < K) hf hb ha e.budget.pos
    (w := weights k) (v := weights k)
    (fun t _ j _ => budget e hk hc (t+1) j) (fun j _ => budget e hk hc n j)
  unfold test at ht
  exact (Nat.mul_le_mul_left _ (bill_le (Trace.rotation_bound hf hu) hn l k)).trans
    (of_decide_eq_true ht)

end CollatzLocal.Narrow.TwinClaim
end
