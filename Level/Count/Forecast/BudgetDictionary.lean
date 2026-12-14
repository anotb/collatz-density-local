module

public import Level.Count.Header.HeaderPacked

/-!
# A short additive dictionary for the signed carry

Each row uses eight distinct positions below 32. After division by 3^9,
a bit denotes an attained quotient. Shifting a mask by one such quotient
and taking a union checks all sums without supplying individual witnesses
for the 1,048,576 entries.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Dictionary

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

def Entry (C v : ℕ) : Prop :=
  ∃ w : BWord, w.length = 32 ∧ ones w = 8 ∧ numerator w = C + 3 ^ 9 * v

def row (C bits u : ℕ) : ℕ :=
  let s := Header.decodePositions 32 8 u
  let x := Header.value s
  if Header.valid 32 s && decide (s.length = 8 ∧ x < 3 ^ 100 ∧ x = C + 3 ^ 9 * (x / 3 ^ 9))
  then bits <<< (x / 3 ^ 9)
  else 0

def addRows (C bits : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, u => row C bits u ||| addRows C bits j (u >>> 40)

private theorem extract {s : List ℕ} {C : ℕ} (hv : Header.valid 32 s = true)
    (hs : s.length = 8) (hx : Header.value s < 3 ^ 100)
    (he : Header.value s = C + 3 ^ 9 * (Header.value s / 3 ^ 9)) :
    Entry C (Header.value s / 3 ^ 9) := by
  obtain ⟨w, hw, ho, hm⟩ := Header.realize_list s hv 100
  rw [hs] at ho
  have hn := numerator_bound w
  rw [ho, hw] at hn
  have hl : numerator w < 3 ^ 100 := by omega
  exact ⟨w, hw, ho, (hm.eq_of_lt_of_lt hl hx).trans he⟩

private theorem row_correct {C bits u i : ℕ} (h : (row C bits u).testBit i = true) :
    ∃ v j, Entry C v ∧ bits.testBit j = true ∧ j + v = i := by
  unfold row at h
  dsimp only at h
  split at h
  · rename_i ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, extract ht.1 ht.2.1 ht.2.2.1 ht.2.2.2, h.2, Nat.sub_add_cancel h.1⟩
  · simp at h

theorem rows_correct {C bits k u i : ℕ} (h : (addRows C bits k u).testBit i = true) :
    ∃ v j, Entry C v ∧ bits.testBit j = true ∧ j + v = i := by
  induction k generalizing u with
  | zero => simp [addRows] at h
  | succ k ih =>
    rw [addRows, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim row_correct ih

def mask (k l m a b c : ℕ) : ℕ :=
  addRows 8675 (addRows 15236 (addRows 14156 1 k a) l b) m c

def complete (bits : ℕ) : Bool :=
  let low := (2 : ℕ) ^ 1048576 - 1
  decide (((bits >>> 54997) &&& low) = low)

private theorem complete_bit {bits i : ℕ} (h : complete bits = true) (hi : i < 1048576) :
    bits.testBit (54997 + i) = true := by
  simp only [complete, decide_eq_true_eq] at h
  have ht := congrArg (fun z : ℕ => z.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.and_true] at ht
  exact ht

theorem dictionary_of_check {k l m a b c : ℕ} (h : complete (mask k l m a b c) = true)
    {i : ℕ} (hi : i < 1048576) :
    ∃ x y z, Entry 14156 x ∧ Entry 8675 y ∧ Entry 15236 z ∧ x + y + z = 54997 + i := by
  have ht := complete_bit h hi
  unfold mask at ht
  obtain ⟨y, j, hy, hj, ey⟩ := rows_correct ht
  obtain ⟨z, k', hz, hk, ez⟩ := rows_correct hj
  obtain ⟨x, l', hx, hl, ex⟩ := rows_correct hk
  have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hl
  exact ⟨x, y, z, hx, hy, hz, by omega⟩

end CollatzLocal.Narrow.Dictionary
end
