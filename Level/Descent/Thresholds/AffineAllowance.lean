module

public import Level.Descent.Thresholds.AffineBallot

/-!
# Reaching score 80 before returning to the line

Each entry in the packed column uses 20 bits. The subsolution inequality
charges all possible first hits of score 80, with different dates allowed.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record.Affine

open Finset CollatzLocal.Rival CollatzLocal.Slide

set_option linter.style.longLine false in
private def credit (b : ℕ) : ℕ :=
  if b < 80 then (0xa770aa76d9a753aa6762a5c989c32f9c3179c2479bb5b9b5f797c6f97c6497c02978c495d14947816e1e26e1a56df9e6ce506c0d46276a6274e6265761e1f5e5675abdf5abd45ab725a83458c84576f14441f443ee4424f43477429ae3b69e3b6883b5c53af48377e934cc334cbb34c7134a033353f3251028ba628b8528a67280e3214d71db4f1db441dae21d7a41bbf41a6611a65d1a6381a50119a9f19288145d3145c2145331407110a6b0eda70eda20ed710ebd20ddfa0d3300d32e0d31c0d2800cd4f0c944 >>> (20*b)) % 1048576 else 1000000

private def rows : ℕ → Bool
  | 0 => true
  | b + 1 => decide (credit b ≤ 1000000 ∧ 2 * credit b ≤ branch credit b) && rows b

private theorem checked {b : ℕ} (hb : b < 80) :
    credit b ≤ 1000000 ∧ 2 * credit b ≤ branch credit b := by
  have get (n : ℕ) (h : rows n = true) (hl : b < n) :
      credit b ≤ 1000000 ∧ 2 * credit b ≤ branch credit b := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [rows, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with rfl|hlt
      · exact h.1
      · exact ih h.2 hlt
  exact get 80 (by decide +kernel) hb

private theorem empty (b : ℕ) : (live b 0).card = 1 := by
  have h : live b 0 = {0} := by
    ext x
    simp only [live, mem_filter, mem_range, pow_zero, mem_singleton]
    exact ⟨fun ⟨l,_⟩ => by omega, by rintro rfl; exact ⟨by decide, fun _ _ _ => by omega⟩⟩
  rw [h, card_singleton]

private theorem pass (n b : ℕ) :
    credit b * (live 80 n).card ≤ 1000000 * (live b n).card := by
  induction n generalizing b with
  | zero =>
    rw [empty, empty, mul_one, mul_one]
    by_cases hb : b < 80
    · exact (checked hb).1
    · simp [credit,hb]
  | succ n ih =>
    by_cases hb : b < 80
    · calc
        _ ≤ credit b * (2 * (live 80 n).card) := Nat.mul_le_mul_left _ (twice _ _)
        _ = 2 * credit b * (live 80 n).card := by ring
        _ ≤ branch credit b * (live 80 n).card := Nat.mul_le_mul_right _ (checked hb).2
        _ ≤ 1000000 * (live b (n+1)).card := by
          rw [branch, step, add_mul, mul_add]
          apply Nat.add_le_add (ih _)
          split
          · exact ih _
          · simp
    · rw [credit, ite_eq_right hb]
      exact Nat.mul_le_mul_left _ (mono (by omega) _)

theorem count (n : ℕ) :
    ((live 80 n).card : ℝ) ≤ 19.5 * ((ballot 27 43 n).card : ℝ) := by
  have he : live 0 n = ballot 27 43 n := by
    ext x
    simp [live, ballot, Clear, Above]
  have h := pass n 0
  rw [he, show credit 0 = 51524 by decide +kernel] at h
  have hu : (51524 : ℝ) * (live 80 n).card ≤ 1000000 * (ballot 27 43 n).card :=
    by exact_mod_cast h
  linarith only [hu, Nat.cast_nonneg (α := ℝ) (ballot 27 43 n).card]

theorem octave {S : Finset ℕ} {n : ℕ}
    (h : ∀ z ∈ S, 0 < z ∧ Nat.log 2 z = n + 4 ∧ z % 3 ≠ 0 ∧ ∀ m, Clear 80 m z) :
    harm S ≤ 19.5 * (0.494 * ((ballot 27 43 n).card / (2 : ℝ) ^ n)) := by
  have hf (x : ℕ) (hx : x ∈ S) : x % (2 ^ n) ∈ live 80 n := rem ((h _ hx).2.2.2 n)
  have hg (a : ℕ) (_ : a ∈ live 80 n) :
      harm (S.filter fun z => z % 2 ^ n = a) ≤ 0.494 / 2 ^ n := by
    refine price_block (a := a) ?_ (fun _ hz => (mem_filter.mp hz).2)
    intro z hz
    obtain ⟨hp,hl,hr,_⟩ := h z (mem_filter.mp hz).1
    exact ⟨(rank_bounds hp hl).1,(rank_bounds hp hl).2,hr⟩
  apply le_trans (harm_total _ hf hg)
  exact (mul_le_mul_of_nonneg_right (count n) (by positivity : (0 : ℝ) ≤ 0.494 / 2 ^ n)).trans_eq
    (by ring)

theorem price_all {S : Finset ℕ} {n : ℕ}
    (h : ∀ z ∈ S, 2 ^ (n + 4) ≤ z ∧ z % 3 ≠ 0 ∧ ∀ m, Clear 80 m z) :
    harm S ≤ 19.5 * (0.494 * price 27 43 n) := by
  let r z := Nat.log 2 z - 4
  let u := S.sup r + 1
  have g (z : ℕ) (hz : z ∈ S) : r z ∈ Ico n u := by
    have ht := Nat.le_log_of_pow_le (by decide) (h z hz).1
    exact mem_Ico.mpr ⟨by unfold r; omega, Nat.lt_succ_of_le (le_sup hz)⟩
  rw [harm_groups _ g]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ballot_sum (p := 27) (q := 43) (by decide) n u) (by norm_num : 0 ≤ (0.494 : ℝ)))
      (by norm_num : 0 ≤ (19.5 : ℝ)))
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun m _ => octave ?_
  intro z hz
  obtain ⟨hm,hr⟩ := mem_filter.mp hz
  obtain ⟨hp,hd',ht⟩ := h z hm
  have := Nat.le_log_of_pow_le (by decide) hp
  unfold r at hr
  exact ⟨lt_of_lt_of_le (by positivity) hp, by omega, hd', ht⟩

end CollatzLocal.Descent.Record.Affine
end
