module

public import Level.Count.Header.HeaderPacked

/-!
# Two ten-mark lists for the carry

A bit at i in the first pass means that c + 3^11 * i is an exact
numerator. A second pass forms the sumset. It is enough to check
every other bit in an interval because the first position starts one
binary place earlier than the upper window.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header.Dict
open CollatzPosDens.Level.FixedTime

def key (i : ℕ) : ℕ :=
  (0x3f1d993637dc38240a797e0cc0d3748e1c13753884ec15a2b17410 >>> (18 * i)) % 262144

def Exact (d r v : ℕ) : Prop :=
  ∃ w : BWord, w.length = d ∧ ones w = r ∧ numerator w = v

def Entry (c v : ℕ) : Prop := Exact 36 10 (c + 3 ^ 11 * v)

def Pair (c : ℕ) : Prop :=
  ∃ s, ∀ t : ℕ, t ≤ 31200 →
    ∃ u v, Entry c u ∧ Entry c v ∧ u + v = s + 2 * t

def row (c bits code : ℕ) : ℕ :=
  let a := decodePositions 64 10 code
  let x := value a
  if valid 36 a && decide (a.length = 10 ∧ x < 3 ^ 100 ∧ x = c + 3 ^ 11 * (x / 3 ^ 11))
  then bits <<< (x / 3 ^ 11)
  else 0

def rows (c bits : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, code => row c bits code ||| rows c bits n (code >>> 60)

def packets (c bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | code :: ps => rows c bits 32 code ||| packets c bits ps

private theorem recover {a : List ℕ} {c : ℕ} (hv : valid 36 a = true)
    (hs : a.length = 10) (hx : value a < 3 ^ 100)
    (he : value a = c + 3 ^ 11 * (value a / 3 ^ 11)) :
    Entry c (value a / 3 ^ 11) := by
  obtain ⟨w, hw, ho, hm⟩ := realize_list a hv 100
  rw [hs] at ho
  have hn := numerator_bound w
  rw [ho, hw] at hn
  have hl : numerator w < 3 ^ 100 := by omega
  exact ⟨w, hw, ho, (hm.eq_of_lt_of_lt hl hx).trans he⟩

private theorem row_correct {c bits code i : ℕ} (h : (row c bits code).testBit i = true) :
    ∃ v j, Entry c v ∧ bits.testBit j = true ∧ j + v = i := by
  unfold row at h
  dsimp only at h
  split at h
  · rename_i ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, recover ht.1 ht.2.1 ht.2.2.1 ht.2.2.2, h.2, Nat.sub_add_cancel h.1⟩
  · simp at h

private theorem rows_correct {c bits n code i : ℕ}
    (h : (rows c bits n code).testBit i = true) :
    ∃ v j, Entry c v ∧ bits.testBit j = true ∧ j + v = i := by
  induction n generalizing code with
  | zero => simp [rows] at h
  | succ n ih =>
    rw [rows, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim row_correct ih

private theorem packets_correct {c bits i : ℕ} {ps : List ℕ}
    (h : (packets c bits ps).testBit i = true) :
    ∃ v j, Entry c v ∧ bits.testBit j = true ∧ j + v = i := by
  induction ps with
  | nil => simp [packets] at h
  | cons a ps ih =>
    rw [packets, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim rows_correct ih

def stripe (w b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => b ||| (stripe w b n <<< w)

private theorem stripe_bit {b i n j : ℕ} (w : ℕ) (hb : b.testBit i = true) (hj : j < n) :
    (stripe w b n).testBit (i + w * j) = true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [stripe, Nat.testBit_or, Bool.or_eq_true]
    cases j with
    | zero => exact Or.inl (by simpa using hb)
    | succ j =>
      right
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.testBit_shiftLeft, Nat.add_sub_cancel,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih (by omega)⟩

def wanted : ℕ := stripe 354 (stripe 2 1 177) 177

private theorem wanted_bit {t : ℕ} (h : t ≤ 31200) : wanted.testBit (2 * t) = true := by
  have hv := stripe_bit (b := 1) (i := 0) (j := t % 177) (n := 177) 2
    (by decide) (by omega)
  have ht := stripe_bit (j := t / 177) (n := 177) 354 hv (by omega)
  rw [show 0 + 2 * (t % 177) + 354 * (t / 177) = 2 * t by omega] at ht
  exact ht

def enough (s bits : ℕ) : Bool := decide (((bits >>> s) &&& wanted) = wanted)

def check (c s : ℕ) (ps : List ℕ) : Bool :=
  enough s (packets c (packets c 1 ps) ps)

theorem of_check {c : ℕ} (s : ℕ) (ps : List ℕ) (h : check c s ps = true) : Pair c := by
  refine ⟨s, ?_⟩
  intro t ht
  simp only [check, enough, decide_eq_true_eq] at h
  have hv := congrArg (fun z : ℕ => z.testBit (2 * t)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, wanted_bit ht, Bool.and_true] at hv
  obtain ⟨v, j, hv, hj, he⟩ := packets_correct hv
  obtain ⟨u, a, hu, ha, hu'⟩ := packets_correct hj
  have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ha
  exact ⟨u, v, hu, hv, by omega⟩

end CollatzLocal.Fold.Header.Dict
end
