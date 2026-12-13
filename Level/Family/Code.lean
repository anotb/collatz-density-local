module

public import Init.Data.Nat.Bitwise.Lemmas

/-!
# Four tail classes cover a ten-bit interval

Bit j in a mask records whether the chosen tails can add to j.
A shift and a union extend the sumset by one list of tails.
-/

@[expose] public section
namespace FourRoute.Ten

structure Tail where
  a : Nat
  b : Nat
  c : Nat
  u : Nat

def Tail.ok (t : Tail) (C : Nat) : Prop :=
  t.c < t.b ∧ t.b < t.a ∧ t.a ≤ 14 ∧
    2 ^ t.a + 3 * 2 ^ t.b + 9 * 2 ^ t.c = C + 81 * t.u

instance (t : Tail) (C : Nat) : Decidable (t.ok C) := by
  unfold Tail.ok
  infer_instance

private def addTails (M : Nat) : List Tail → Nat
  | [] => 0
  | t :: ts => (M <<< t.u) ||| addTails M ts

private def valid (C : Nat) : List Tail → Bool
  | [] => true
  | t :: ts => decide (t.ok C) && valid C ts

private theorem peel {C M j : Nat} {ts : List Tail} (hv : valid C ts = true)
    (hj : (addTails M ts).testBit j = true) :
    ∃ t : Tail, t.ok C ∧ ∃ i : Nat, M.testBit i = true ∧ t.u + i = j := by
  induction ts with
  | nil => simp [addTails] at hj
  | cons t ts ih =>
    rw [valid, Bool.and_eq_true] at hv
    rw [addTails, Nat.testBit_or, Bool.or_eq_true] at hj
    rcases hj with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      exact ⟨t, of_decide_eq_true hv.1, j - t.u, h.2, Nat.add_sub_of_le (of_decide_eq_true h.1)⟩
    · exact ih hv.2 h

private def tails1 : List Tail :=
  [⟨6, 1, 0, 0⟩,
   ⟨8, 4, 1, 3⟩,
   ⟨8, 6, 2, 5⟩,
   ⟨12, 3, 0, 50⟩,
   ⟨12, 5, 1, 51⟩,
   ⟨12, 9, 2, 69⟩,
   ⟨12, 9, 8, 97⟩,
   ⟨12, 11, 5, 129⟩,
   ⟨14, 4, 0, 202⟩,
   ⟨14, 8, 1, 211⟩,
   ⟨14, 8, 7, 225⟩,
   ⟨14, 10, 4, 241⟩]

private def mask1 : Nat :=
  0x200020008040000000000000000020000000200000020000c000000000029

private theorem ok1 : valid 79 tails1 = true := by decide +kernel
private theorem extend1 : addTails 1 tails1 = mask1 := by decide +kernel

private def tails2 : List Tail :=
  [⟨6, 5, 0, 0⟩,
   ⟨8, 6, 5, 7⟩,
   ⟨12, 3, 1, 49⟩,
   ⟨12, 7, 4, 55⟩,
   ⟨12, 9, 5, 71⟩,
   ⟨14, 4, 1, 201⟩,
   ⟨14, 6, 2, 203⟩,
   ⟨14, 10, 3, 239⟩,
   ⟨14, 10, 9, 295⟩,
   ⟨14, 12, 0, 352⟩,
   ⟨14, 12, 6, 359⟩]

private def mask2 : Nat :=
  0x1020102040a040001000100040201030001010616001520562c0100000114a906011400011015860507441279168102040b5f0001040100010411021640071a000014a016de0000000014a9

private theorem ok2 : valid 169 tails2 = true := by decide +kernel
private theorem extend2 : addTails mask1 tails2 = mask2 := by decide +kernel

private def tails3 : List Tail :=
  [⟨8, 4, 3, 0⟩,
   ⟨8, 6, 0, 1⟩,
   ⟨12, 5, 3, 48⟩,
   ⟨12, 9, 0, 65⟩,
   ⟨12, 9, 6, 72⟩,
   ⟨12, 11, 1, 122⟩,
   ⟨12, 11, 7, 136⟩,
   ⟨14, 2, 1, 198⟩,
   ⟨14, 8, 3, 208⟩,
   ⟨14, 10, 2, 236⟩,
   ⟨14, 10, 8, 264⟩]

private def mask3 : Nat :=
  0x1020102142a142143e1c3449f0691034163157e171b9769f72f5757e7df37ff3f9f5fd7771fffaf57bf5ff77f7fd7ffd7ffff7ffffff7ffffffffff7f5ff7ffff5fffffffffffffffffffffffffff9b1f7fbfff56ffdf7f74071ebb56fffc1ffe0014bdf23fff000000003dfb

private theorem ok3 : valid 376 tails3 = true := by decide +kernel
private theorem extend3 : addTails mask2 tails3 = mask3 := by decide +kernel

private def tails4 : List Tail :=
  [⟨2, 1, 0, 0⟩,
   ⟨8, 5, 3, 5⟩,
   ⟨10, 6, 1, 15⟩,
   ⟨10, 8, 0, 22⟩,
   ⟨10, 8, 6, 29⟩,
   ⟨14, 5, 4, 205⟩,
   ⟨14, 7, 1, 207⟩,
   ⟨14, 11, 0, 278⟩,
   ⟨14, 11, 6, 285⟩,
   ⟨14, 13, 5, 509⟩,
   ⟨14, 13, 11, 733⟩]

private def mask4 : Nat :=
  0x20402042854284287c386893e0d220682c62afc2e372ed3ee5eaeafcfbe6ffe7f7ebfeeefffffdfbf7fbfeefeffafffaffffeffffffeffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff07bf7effbffb

private theorem ok4 : valid 19 tails4 = true := by decide +kernel
private theorem extend4 : addTails mask3 tails4 = mask4 := by decide +kernel

private theorem interval : ((mask4 >>> 100) &&& (2^1024 - 1)) = 2^1024 - 1 := by
  decide +kernel

private theorem covered {k w i : Nat} (h : ((k >>> 100) &&& (2^w - 1)) = 2^w - 1)
    (hi : i < w) : k.testBit (100+i) = true := by
  have he := congrArg (fun x : Nat => x.testBit i) h
  change ((k >>> 100) &&& (2^w - 1)).testBit i = (2^w - 1 : Nat).testBit i at he
  rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.and_true] at he

/-- The shift of each tail is subtracted in the four-letter block. -/
theorem ten (d : Nat) (hd : d < 1024) :
    ∃ x y z v : Tail, x.ok 79 ∧ y.ok 169 ∧ z.ok 376 ∧ v.ok 19 ∧
      x.u + y.u + z.u + v.u + d = 1123 := by
  let i := 1023 - d
  have hi : i < 1024 := by unfold i; omega
  have h := covered (k := mask4) (w := 1024) (i := i) interval hi
  rw [← extend4] at h
  obtain ⟨v, hv, a, ha, h4⟩ := peel ok4 h
  rw [← extend3] at ha
  obtain ⟨z, hz, b, hb, h3⟩ := peel ok3 ha
  rw [← extend2] at hb
  obtain ⟨y, hy, c, hc, h2⟩ := peel ok2 hb
  rw [← extend1] at hc
  obtain ⟨x, hx, e, he, h1⟩ := peel ok1 hc
  have he' := Nat.testBit_one_eq_true_iff_self_eq_zero.mp he
  exact ⟨x, y, z, v, hx, hy, hz, hv, by unfold i at h4; omega⟩

end FourRoute.Ten
end
