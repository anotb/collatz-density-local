module
public import CuspHeader
import Mathlib.Tactic.Ring

/-! Count the short columns of a product of duration histograms. -/
public section
namespace CollatzLocal.Fold.Header.Dusk
open Finset

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

@[expose] def below (K H : ℕ) : ℕ := H % (2 ^ (112*K)) % (2^112-1)

variable {α : Type} {s : Finset α} {c : α → ℕ} {K H m bad : ℕ}

private theorem fold (s : Finset α) (c : α → ℕ) :
    (∑ i ∈ s, (2:ℕ)^(112*c i)) ≡ s.card [MOD 2^112-1] := by
  classical
  have h : (2:ℕ)^112 ≡ 1 [MOD 2^112-1] := by decide +kernel
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,card_empty]
  | @insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, pow_mul, Nat.add_comm s.card]
    have hh := h.pow (c x)
    rw [one_pow] at hh
    exact hh.add ih

theorem count (s : Finset α) (c : α → ℕ) (K : ℕ) (small : s.card < 2^112-1)
    (sum : (∑ i ∈ s, (2:ℕ)^(112*c i)) = H) :
    (s.filter (fun i => c i < K)).card = below K H := by
  cases K with
  | zero => simp [below,Nat.mod_one]
  | succ k =>
    let A := s.filter (fun i => c i < k+1)
    let B := s.filter (fun i => ¬ c i < k+1)
    have hc : A.card < 2^112-1 :=
      (card_le_card (filter_subset (fun i => c i < k+1) s)).trans_lt small
    have bound : (∑ i ∈ A, (2:ℕ)^(112*c i)) < 2^(112*(k+1)) := by
      calc
        _ ≤ ∑ _i ∈ A, (2:ℕ)^(112*k) := by
          apply sum_le_sum
          intro i hi
          exact Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_left 112 (Nat.le_of_lt_succ (mem_filter.mp hi).2))
        _ = A.card * 2^(112*k) := by rw [sum_const, smul_eq_mul]
        _ < 2^112 * 2^(112*k) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = 2^(112*(k+1)) := by rw [← pow_add]; congr 1; omega
    have hB : (2:ℕ)^(112*(k+1)) ∣ ∑ i ∈ B, (2:ℕ)^(112*c i) := by
      apply Finset.dvd_sum
      intro i hi
      exact pow_dvd_pow _ (Nat.mul_le_mul_left 112 (Nat.le_of_not_lt (mem_filter.mp hi).2))
    have h : (∑ i ∈ A, (2:ℕ)^(112*c i)) + ∑ i ∈ B, (2:ℕ)^(112*c i) = H :=
      (sum_filter_add_sum_filter_not s (fun i => c i < k+1) _).trans sum
    unfold below
    rw [← h, Nat.add_mod, Nat.mod_eq_zero_of_dvd hB, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt bound]
    change A.card = _
    exact (Nat.mod_eq_of_lt hc).symm.trans (fold A c).symm

theorem cut (s : Finset α) (c : α → ℕ) (card : s.card = m)
    (sum : (∑ i ∈ s, (2:ℕ)^(112*c i)) = H)
    (size : m < 2^112-1) (test : below K H ≤ bad) :
    (s.filter (fun i => c i < K)).card ≤ bad :=
  (count s c K (by rwa [card]) sum).trans_le test

#print axioms count
#print axioms cut
end CollatzLocal.Fold.Header.Dusk
end
