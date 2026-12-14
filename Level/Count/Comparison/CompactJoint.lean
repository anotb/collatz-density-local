module

public import Level.Count.Comparison.CompactClass
public import Level.Count.Comparison.CompactFifteen
public import Level.Count.Comparison.CompactWide
public import Level.Count.Comparison.CompactShortPairA
public import Level.Count.Comparison.CompactShortPairB
public import Level.Count.Comparison.CompactShortPairC
public import Level.Count.Comparison.CompactShortPairD
public import Level.Count.Comparison.CompactShortPairE

/-!
# Two headers from one table of lifts

The entire table supplies thirteen trits with five marks in 950
positions.  At twelve trits any of three lifts will do, and the
additional check selects a witness fitting in 685 positions.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact.Lane
open CollatzLocal.Batch
open CollatzLocal.Fold

variable {i n z a b c s u : ℕ}

private theorem digit_late (hi : i < n) (z : ℕ) :
    digit (late n z) i = flag 685 (digit (first n z) i) := by
  have hl : first n z < base ^ n := by
    rw [first, copies]
    exact (Nat.and_le_right ..).trans_lt (vec_lt (const_fits (by decide)))
  have hc : Clean n (digit (first n z)) := by
    intro j hj
    rw [first, digit_mask, copies, digit_vec (const_fits (by decide : 4095 < base)) hj]
    exact (Nat.and_le_right ..).trans_lt (by decide)
  have he := above_vec hc (by decide : 685 ≤ high)
  rw [vec_digit hl] at he
  rw [late, he]
  apply digit_vec _ hi
  intro j _
  change flag 685 (digit (first n z) j) < base
  unfold flag
  split <;> decide

private theorem small_first (hi : i < n) (ht : late n a &&& late n b &&& late n c = 0) :
    digit (first n a) i < 685 ∨ digit (first n b) i < 685 ∨ digit (first n c) i < 685 := by
  have h := congrArg (fun x => digit x i) ht
  simp only [digit_mask, digit_late hi, show digit 0 i = 0 by simp [digit]] at h
  by_contra! hh
  rw [flag, flag, flag, if_pos hh.1, if_pos hh.2.1, if_pos hh.2.2] at h
  exact (by decide : ¬ (1 : ℕ) &&& 1 &&& 1 = 0) h

private theorem shorter (hc : check 950 5 11 u n z = true) (hu : u ≡ s [MOD 3 ^ 12])
    (hi : i < n) (he : digit (first n z) i < 685) :
    Header.Realizes 685 5 23 (1 + 3 ^ 11 * (s + i)) := by
  have ht := packet_trim hc hi (d := 685) (Or.inr he)
  obtain ⟨w, hw, ho, hm⟩ := ht
  exact ⟨w, hw, ho, (hm.of_dvd (by decide : 3 ^ 23 ∣ (3 : ℕ) ^ (11+13))).trans
    (((hu.add_right i).mul_left' (3 ^ 11)).add_left 1)⟩

private theorem Joint.parts (h : Joint s n) :
    Cover 950 5 11 s n ∧ Cover 950 5 11 (3 ^ 12 + s) n ∧
      Cover 950 5 11 (2 * 3 ^ 12 + s) n := by
  induction h with
  | packet a b c hc =>
    simp only [triple, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨.packet a hc.1.1.1, .packet b hc.1.1.2, .packet c hc.1.2⟩
  | @join s n m _ _ ih jh =>
    obtain ⟨ha, hb, hc⟩ := jh
    rw [← add_assoc] at hb hc
    exact ⟨ih.1.join ha, ih.2.1.join hb, ih.2.2.join hc⟩

private theorem Joint.low (h : Joint s n) (hi : i < n) :
    Header.Realizes 685 5 23 (1 + 3 ^ 11 * (s + i)) := by
  induction h generalizing i with
  | packet a b c hc =>
    simp only [triple, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, ht⟩ := hc
    rcases small_first hi ht with hx | hx | hx
    · exact shorter ha Nat.ModEq.rfl hi hx
    · exact shorter hb (by rw [Nat.modulus_add_modEq_iff]) hi hx
    · exact shorter hc (by rw [Nat.mul_modulus_add_modEq_iff]) hi hx
  | @join s n m _ _ ih jh =>
    by_cases hb : i < n
    · exact ih hb
    rw [show s + i = s + n + (i - n) by omega]
    exact jh (by omega)

private theorem all_lifts : Joint 0 (3 ^ 12) :=
  (blockShortPairA.join blockShortPairB).join
    ((blockShortPairC.join blockShortPairD).join blockShortPairE)

theorem writes950 : Header.Writes 950 5 11 13 1 := by
  obtain ⟨a, b, c⟩ := all_lifts.parts
  have h : Cover 950 5 11 0 (3 ^ 13) := (a.join b).join c
  exact h.writes

theorem writes685 : Header.Writes 685 5 11 12 1 := by
  intro i hi
  simpa only [zero_add] using all_lifts.low hi

end CollatzLocal.Narrow.Compact.Lane

namespace CollatzLocal.Narrow.Compact
open CollatzLocal.Fold

theorem full935 : Header.Full 935 9 27 :=
  Header.combine (R := 4) (k := 11) (h := 12) (g := 5) (D := 250) (d := 685)
    (by decide) full250 Lane.writes685

theorem full1550 : Header.Full 1550 8 27 :=
  Header.combine (R := 3) (k := 11) (h := 13) (g := 5) (D := 600) (d := 950)
    (by decide) full600 Lane.writes950

end CollatzLocal.Narrow.Compact
end
