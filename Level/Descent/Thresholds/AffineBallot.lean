module

public import Level.Descent.Thresholds.Receiver

/-!
# A ballot estimate with an initial allowance

A shortcut raises the score by 16 or lowers it by 27. Count words
strictly above zero after each step when the initial score is b.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record.Affine

open Finset CollatzLocal.Rival CollatzLocal.Slide

def Clear (b n x : ℕ) : Prop := ∀ i, 0 < i → i ≤ n → 27 * i < b + 43 * oddCount x i

instance instClear (b n x : ℕ) : Decidable (Clear b n x) :=
  decidable_of_iff (∀ i < n, 27 * (i+1) < b + 43 * oddCount x (i+1)) (by
    constructor
    · rintro h (_ | i) hi hn
      · omega
      exact h i (by omega)
    · intro h i hi
      exact h (i+1) (by omega) (by omega))

def live (b n : ℕ) : Finset ℕ := (range (2 ^ n)).filter (Clear b n)

variable {b n x : ℕ}

theorem periodic (x n : ℕ) : Clear b n (x + 2 ^ n) ↔ Clear b n x := by
  constructor <;> intro h j hj hle <;> specialize h j hj hle <;>
    rw [count_period x n j hle] at * <;> exact h

theorem rem (h : Clear b n x) : x % 2 ^ n ∈ live b n := by
  have eq (y i : ℕ) : Clear b n (y + 2 ^ n * i) ↔ Clear b n y := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ, ← add_assoc, periodic, ih]
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
    (eq (x % 2 ^ n) (x / 2 ^ n)).mp (by rw [Nat.mod_add_div]; exact h)⟩

private theorem last :
    Clear b (n+1) x ↔ Clear b n x ∧ 27 * (n+1) < b + 43 * oddCount x (n+1) := by
  constructor
  · exact fun h => ⟨fun j hj hle => h j hj (by omega), h (n+1) (by omega) le_rfl⟩
  · rintro ⟨h,e⟩ j hj hle
    rcases Nat.eq_or_lt_of_le hle with rfl | lt
    · exact e
    · exact h j hj (by omega)

def branch (f : ℕ → ℕ) (b : ℕ) : ℕ :=
  f (b+16) + if 27 < b then f (b-27) else 0

def total (n : ℕ) (f : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ x ∈ live b n, f (b + 43 * oddCount x n - 27 * n)

private theorem update (b n i : ℕ) (hi : 27 * n ≤ b + 43 * i) (f : ℕ → ℕ) :
    (if 27 * (n+1) < b + 43 * i then f (b + 43 * i - 27 * (n+1)) else 0) +
    (if 27 * (n+1) < b + 43 * (i+1) then f (b + 43 * (i+1) - 27 * (n+1)) else 0)
    = branch f (b + 43 * i - 27 * n) := by
  rw [branch, ite_eq_left (show 27 * (n+1) < b + 43 * (i+1) by omega),
    show b + 43 * (i+1) - 27 * (n+1) = b + 43 * i - 27 * n + 16 by omega,
    show b + 43 * i - 27 * (n+1) = b + 43 * i - 27 * n - 27 by omega,
    add_comm]
  split_ifs <;> first | rfl | omega

private theorem extend (n : ℕ) (f : ℕ → ℕ) (b : ℕ) :
    total (n+1) f b = total n (branch f) b := by
  rw [total, live, sum_filter, pow_succ, Nat.mul_two, sum_range_add,
    ← sum_add_distrib, total, live, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.add_comm (2 ^ n)]
  simp only [last, periodic, count_step]
  by_cases h : Clear b n x
  · have hi : 27 * n ≤ b + 43 * oddCount x n := by
      rcases n.eq_zero_or_pos with he|he
      · rw [he]; omega
      exact (h n he le_rfl).le
    rw [oddCount]
    rcases Nat.mod_two_eq_zero_or_one (advance x n) with he|he <;>
      unfold advance at * <;> simp [he, h, add_comm] <;>
      simpa only [add_comm] using update b n (oddCount x n) hi f
  · simp [h]

private theorem split (n : ℕ) (f : ℕ → ℕ) (b : ℕ) :
    total (n+1) f b = branch (total n f) b := by
  induction n generalizing f b with
  | zero =>
    have eq (g : ℕ → ℕ) (c : ℕ) : total 0 g c = g c := by
      have ht : Clear c 0 0 := fun _ _ _ => by omega
      have he : live c 0 = {0} := by
        ext j
        simp only [live, mem_filter, mem_range, pow_zero, mem_singleton]
        exact ⟨fun ⟨l,_⟩ => by omega, by rintro rfl; exact ⟨by decide,ht⟩⟩
      simp [total, he, oddCount]
    rw [extend, eq, branch, branch, eq, eq]
  | succ n ih =>
    rw [extend, ih, branch, branch, extend n f, extend n f]

theorem step (n b : ℕ) :
    (live b (n+1)).card = (live (b+16) n).card +
      if 27 < b then (live (b-27) n).card else 0 := by
  simpa [total, branch] using split n (fun _ => 1) b

theorem twice (n b : ℕ) : (live b (n+1)).card ≤ 2 * (live b n).card := by
  have h := extend n (fun _ => 1) b
  simp only [total, sum_const, smul_eq_mul, mul_one] at h
  have hr : 2 * (live b n).card = ∑ _ ∈ live b n, 2 := by simp [mul_comm]
  rw [h, hr]
  refine sum_le_sum fun x _ => ?_
  simp only [branch]
  split <;> decide

theorem mono {b c : ℕ} (h : b ≤ c) (n : ℕ) : (live b n).card ≤ (live c n).card := by
  refine card_le_card ?_
  intro x hx
  obtain ⟨hm,hx⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hm,?_⟩
  intro j hj hl
  exact (hx j hj hl).trans_le (Nat.add_le_add_right h _)

end CollatzLocal.Descent.Record.Affine
end
