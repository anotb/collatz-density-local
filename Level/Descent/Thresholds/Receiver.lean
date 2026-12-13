module

public import Level.Descent.Thresholds.Slices

/-! Summing the cost of the sixteen high digits over the surviving low digits. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

variable {S : Finset ℕ} {p q n : ℕ}

theorem forget (x b : ℕ) (h : Steep p q x) : x % 2 ^ b ∈ ballot p q b := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  have eq (y i : ℕ) : Above p q b (y + 2 ^ b * i) ↔ Above p q b y := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,← add_assoc,above_period,ih]
  exact (eq (x % 2 ^ b) (x / 2 ^ b)).mp (by rw [Nat.mod_add_div]; exact h b)

theorem single_octave (h : ∀ z ∈ S, 0 < z ∧ Nat.log 2 z = n + 4 ∧ z % 3 ≠ 0 ∧
    Steep p q z) :
    harm S ≤ 0.494 * ((ballot p q n).card / (2 : ℝ) ^ n) := by
  have hf (x : ℕ) (hx : x ∈ S) : x % (2 ^ n) ∈ ballot p q n :=
    forget _ _ (h _ hx).2.2.2
  have hg (a : ℕ) (_ : a ∈ ballot p q n) :
      harm (S.filter fun z => z % 2 ^ n = a) ≤ 0.494 / 2 ^ n := by
    refine price_block (a := a) ?_ (fun _ hz => (mem_filter.mp hz).2)
    intro z hz
    obtain ⟨hp,hl,hr,_⟩ := h z (mem_filter.mp hz).1
    exact ⟨(rank_bounds hp hl).1,(rank_bounds hp hl).2,hr⟩
  exact (harm_total _ hf hg).trans_eq (by ring)

theorem receiver_price (hd : q < 2 * p)
    (h : ∀ z ∈ S, 2 ^ (n + 4) ≤ z ∧ z % 3 ≠ 0 ∧ Steep p q z) :
    harm S ≤ 0.494 * price p q n := by
  let r z := Nat.log 2 z - 4
  let u := S.sup r + 1
  have g (z : ℕ) (hz : z ∈ S) : r z ∈ Ico n u := by
    have ht := Nat.le_log_of_pow_le (by decide) (h z hz).1
    exact mem_Ico.mpr ⟨by unfold r; omega, Nat.lt_succ_of_le (le_sup hz)⟩
  rw [harm_groups _ g]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ballot_sum hd n u) (by norm_num :
    0 ≤ (0.494 : ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun m _ => single_octave ?_
  intro z hz
  obtain ⟨hm,hr⟩ := mem_filter.mp hz
  obtain ⟨hp,hd',ht⟩ := h z hm
  have := Nat.le_log_of_pow_le (by decide) hp
  unfold r at hr
  exact ⟨lt_of_lt_of_le (by positivity) hp, by omega, hd', ht⟩

end CollatzLocal.Descent.Record
end
