module

public import Level.Count.Forecast.NativeDefs
public import Level.Count.Word.Value

/-!
# Binary prefixes specified by the exponents of their numerator

The first forty exponents are packed in descending order in byte slots.
The final exponent is zero. Only distinct, valid rows can earn a charge.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeSeed

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Fold

def legal : ℕ → ℕ → ℕ → Bool
  | 0, t, _ => decide (0 < t)
  | n+1, t, q => decide (q % 256 < t) && legal n (q % 256) (q / 256)

def value : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, q => 2 ^ (q % 256) + 3 * value n (q / 256)

def word : ℕ → ℕ → ℕ → BWord
  | 0, t, _ => List.replicate (t-1) false ++ [true]
  | n+1, t, q => List.replicate (t - (q % 256 + 1)) false ++
      (true :: word n (q % 256) (q / 256))

private theorem pad (t : ℕ) (w : BWord) :
    numerator (List.replicate t false ++ w) = numerator w := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ, List.cons_append, numerator, ih]

private theorem zero_count (t : ℕ) : List.count true (List.replicate t false) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ, List.count_cons_of_ne (by decide : false ≠ true), ih]

theorem valid {n t q : ℕ} (hl : legal n t q = true) :
    (word n t q).length = t ∧ ones (word n t q) = n+1 ∧
    (word n t q).getLast? = some true ∧ numerator (word n t q) = value n q := by
  induction n generalizing t q with
  | zero =>
    simp only [legal, decide_eq_true_eq] at hl
    rw [word, List.length_append, List.length_replicate, List.length_singleton, ones_append,
      List.getLast?_append_of_ne_nil _ (by simp : [true] ≠ []), pad]
    exact ⟨by omega, by simp [ones, zero_count], rfl, rfl⟩
  | succ n ih =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨hw,hd,he,hv⟩ := ih hl.2
    have ht : (true :: word n (q%256) (q/256)).getLast? = some true := by
      generalize word n (q%256) (q/256) = w at he ⊢
      cases w with
      | nil => rfl
      | cons b w => rw [List.getLast?_cons_cons,he]
    rw [word, List.length_append, List.length_replicate, List.length_cons, hw,
      ones_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), ht,
      pad, numerator, hw, hv, value]
    have h0 : ones (List.replicate (t - (q%256 + 1)) false) = 0 := by simp [ones, zero_count]
    have h1 (w : BWord) : ones (true :: w) = ones w + 1 := by simp [ones]
    rw [h0, zero_add, h1, hd]
    exact ⟨by omega,rfl,rfl,rfl⟩

abbrev Seeds := ℕ → ℕ
def total : ℕ := 576
def duration (S : Seeds) (i : ℕ) := S i % 256
def start (S : Seeds) (i : ℕ) := (S i >>> 8) % 2 ^ 20
def finish (S : Seeds) (i : ℕ) := (S i >>> 28) % 2 ^ 20
def creditN (S : Seeds) (i : ℕ) := (S i >>> 48) % 2 ^ 32
def code (S : Seeds) (i : ℕ) := S i >>> 80
def num (S : Seeds) (i : ℕ) := value 40 (code S i)
def tag (S : Seeds) (i : ℕ) := 2 ^ 160 * duration S i + num S i
def branch (S : Seeds) (i : ℕ) := word 40 (duration S i) (code S i)

def acceptable (S : Seeds) (i : ℕ) : Bool :=
  decide (duration S i ≤ 152 ∧ legal 40 (duration S i) (code S i) = true ∧
    num S i % 3 ^ 41 = (23967703934892055739 * 2 ^ duration S i) % 3 ^ 41 ∧
    tag S i < tag S (i+1))

structure Valid (S : Seeds) : Prop where
  rows : ∀ i < total, acceptable S i = true

variable {S : Seeds} {i : ℕ}

theorem Valid.spec (s : Valid S) (hi : i < total) :
    duration S i ≤ 152 ∧ legal 40 (duration S i) (code S i) = true ∧
    num S i % 3 ^ 41 = (23967703934892055739 * 2 ^ duration S i) % 3 ^ 41 ∧
    tag S i < tag S (i+1) := by
  simpa only [acceptable, decide_eq_true_eq] using s.rows i hi

theorem Valid.word_spec (s : Valid S) (hi : i < total) :
    (branch S i).length = duration S i ∧ ones (branch S i) = 41 ∧
    (branch S i).getLast? = some true ∧ numerator (branch S i) = num S i :=
  valid (s.spec hi).2.1

theorem Valid.residue (s : Valid S) (hi : i < total) :
    headResidue 41 (branch S i) = ↑(23967703934892055739 : ℕ) := by
  obtain ⟨hl,_,_,hn⟩ := s.word_spec hi
  have h : boff (branch S i) * 2 ^ (branch S i).length = ((num S i : ℤ) : ℚ) := by
    rw [Int.cast_natCast, ← hn, numerator_id, mul_comm]
  have hc : (num S i : ResidueGroup 41) =
      ↑(23967703934892055739 * 2 ^ duration S i : ℕ) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (s.spec hi).2.2.1
  have htwo : (↑(2 : ℕ) : ResidueGroup 41) = 2 := by norm_num
  rw [headResidue, dyadicRed_boff _ _ h, Int.cast_natCast, hc, hl, Nat.cast_mul, Nat.cast_pow,
    htwo, mul_assoc, two_pow_mul_inv_two_pow, mul_one]

private theorem Valid.tag_lt (s : Valid S) {i j : ℕ} (h : i < j) (hj : j ≤ total) :
    tag S i < tag S j := by
  induction j, h using Nat.le_induction with
  | base => exact (s.spec hj).2.2.2
  | succ j _ ih => exact (ih (by omega)).trans (s.spec hj).2.2.2

theorem Valid.injective (s : Valid S) : Set.InjOn (branch S) (↑(range total) : Set ℕ) := by
  intro i hi j hj he
  have h1 := mem_range.mp hi
  have h2 := mem_range.mp hj
  obtain ⟨ha,_,_,hb⟩ := s.word_spec h1
  obtain ⟨hc,_,_,hd⟩ := s.word_spec h2
  have ht : tag S i = tag S j := by rw [tag,tag,← ha,← hb,← hc,← hd,he]
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((s.tag_lt hij h2.le).ne ht).elim
  · exact hij
  · exact ((s.tag_lt hij h1.le).ne ht.symm).elim

end CollatzLocal.Narrow.NativeSeed
end
