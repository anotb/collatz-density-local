module

public import Init.Data.Nat.Bitwise.Lemmas

/-!
# A five-trit certificate for the inverse tree

Entry u of the first integer occupies bits 17u through 17u+16 and
is a vertex weight in units of 1/100000. The second table holds
lower bounds for (3/2^e)^(3/4) scaled by 10^7, in 24-bit fields.
The tests use a sixth trit because a letter divides by three.
-/

@[expose] public section
namespace FourRoute.Ten.Tree

def vertices : Nat :=
  0x474783902000017f8aaf280001222b28570000241d430cd00000c070c8e2000043d81ee6400006bc40ffa80000a4263c48000031190a20c0000547586d40000030933b0d800019fbc569d00004bb2c918000001adfb89d4000086c3450900000cac21d480000128a49afe000044222655800012ced1276000005bde8d5e000056868a3b4000063500aeb8000045657422000012354a26200001cd9c6c5e00003d2c9245c0000c9182d3c00002f9b41f5100000b2154a0c0000741a962a4000185f11e7d80000627e4ff600001f828f9800000412b0a8f00000471f1a008000203c2546a00002b6443b0400001f0c9ca400000bc2f26b580001db823c60000010b355310000044d42b224000061850e4d8000092ec4014000022e2ce98c0000c35007388000033755a0580002222e502100002f4bc583200002d90acbb800008cb766e580000f5da2943000018224893c00004c131de480000c6f70d3c800006956e7dc0000324e495e400008ac50a92800003220339a000012a366fe500001c5304f70000033478e7f40000c9b9297c800010cf41e9900000be50e0fc000068e714eac0000d2971cb3800008e10764e00002bf40ef4c00002bbb077380000428321af000011bf077f2000043fac3894000018d01f4dc00011f3b3445000018158278c000011d0d435e00004119aab2800009a46153000000cb125bbb00002f4b4e0f80000

def multipliers : Nat :=
  0x15bd00248f003d7c00676800ade901247c01ebe6033b45056f4c0923e10f5f3119da2d2b7a67491f097af98aced16e000000

def val (u : Nat) : Nat := (vertices >>> (17 * (u % 243))) % 131072

def coeff (a : Nat) : Nat := (multipliers >>> (24 * a)) % 16777216

def child (u a : Nat) : Nat := (2^a * u - 1) / 3

def edge (u a : Nat) : Nat :=
  if 2 ^ a * u % 3 = 1 ∧ ¬ 3 ∣ child u a then coeff a * val (child u a) else 0

def score (u : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => score u k + edge u (k+1)

private def verify (r : Nat) : Nat → Bool
  | 0 => true
  | i+1 => decide (101 * 10000000 * val (r+i) ≤ 100 * score (r+i) 16) && verify r i

private def powers : Nat → Bool
  | 0 => true
  | i+1 => decide (coeff (i+1) ^ 4 * 2 ^ (3*(i+1)) ≤ 27 * 10 ^ 28) && powers i

theorem val_tip : val 5 = 25993 := by decide +kernel

theorem val_lt (u : Nat) : val u < 131072 := Nat.mod_lt _ (by decide)

private def Group (j : Nat) : Prop := verify (27*j) 27 = true

private theorem extend {j : Nat} (h : Group j) (hs : ∀ i < j, Group i) :
    ∀ i < j+1, Group i := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
  · exact hs i hh
  · exact h

private theorem check0 : Group 0 := by unfold Group; decide +kernel
private theorem check1 : Group 1 := by unfold Group; decide +kernel
private theorem check2 : Group 2 := by unfold Group; decide +kernel
private theorem check3 : Group 3 := by unfold Group; decide +kernel
private theorem check4 : Group 4 := by unfold Group; decide +kernel
private theorem check5 : Group 5 := by unfold Group; decide +kernel
private theorem check6 : Group 6 := by unfold Group; decide +kernel
private theorem check7 : Group 7 := by unfold Group; decide +kernel
private theorem check8 : Group 8 := by unfold Group; decide +kernel
private theorem check9 : Group 9 := by unfold Group; decide +kernel
private theorem check10 : Group 10 := by unfold Group; decide +kernel
private theorem check11 : Group 11 := by unfold Group; decide +kernel
private theorem check12 : Group 12 := by unfold Group; decide +kernel
private theorem check13 : Group 13 := by unfold Group; decide +kernel
private theorem check14 : Group 14 := by unfold Group; decide +kernel
private theorem check15 : Group 15 := by unfold Group; decide +kernel
private theorem check16 : Group 16 := by unfold Group; decide +kernel
private theorem check17 : Group 17 := by unfold Group; decide +kernel
private theorem check18 : Group 18 := by unfold Group; decide +kernel
private theorem check19 : Group 19 := by unfold Group; decide +kernel
private theorem check20 : Group 20 := by unfold Group; decide +kernel
private theorem check21 : Group 21 := by unfold Group; decide +kernel
private theorem check22 : Group 22 := by unfold Group; decide +kernel
private theorem check23 : Group 23 := by unfold Group; decide +kernel
private theorem check24 : Group 24 := by unfold Group; decide +kernel
private theorem check25 : Group 25 := by unfold Group; decide +kernel
private theorem check26 : Group 26 := by unfold Group; decide +kernel

private theorem ok : ∀ j < 27, Group j := by
  apply extend check26
  apply extend check25
  apply extend check24
  apply extend check23
  apply extend check22
  apply extend check21
  apply extend check20
  apply extend check19
  apply extend check18
  apply extend check17
  apply extend check16
  apply extend check15
  apply extend check14
  apply extend check13
  apply extend check12
  apply extend check11
  apply extend check10
  apply extend check9
  apply extend check8
  apply extend check7
  apply extend check6
  apply extend check5
  apply extend check4
  apply extend check3
  apply extend check2
  apply extend check1
  apply extend check0
  intro i hi
  omega

private theorem bounds : powers 16 = true := by decide +kernel

private theorem verified {r k : Nat} (h : verify r k = true) :
    ∀ i < k, 101 * 10000000 * val (r+i) ≤ 100 * score (r+i) 16 := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [verify, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h.2 i hlt
    · exact of_decide_eq_true h.1

private theorem checked {k : Nat} (h : powers k = true) :
    ∀ a, 1 ≤ a → a ≤ k → coeff a ^ 4 * 2 ^ (3*a) ≤ 27 * 10 ^ 28 := by
  induction k with
  | zero => intro a ha hb; omega
  | succ k ih =>
    rw [powers, Bool.and_eq_true] at h
    intro a ha hb
    rcases Nat.lt_or_eq_of_le hb with hlt | he
    · exact ih h.2 a ha (Nat.le_of_lt_succ hlt)
    · rw [he]
      exact of_decide_eq_true h.1

theorem coeff_le {a : Nat} (ha : 1 ≤ a) (hb : a ≤ 16) :
    coeff a ^ 4 * 2 ^ (3*a) ≤ 27 * 10 ^ 28 := checked bounds a ha hb

theorem residue (u : Nat) :
    101 * 10000000 * val (u % 729) ≤ 100 * score (u % 729) 16 := by
  have h := verified (r := 27 * (u % 729 / 27)) (k := 27)
    (ok (u % 729 / 27) (by omega)) (u % 729 % 27) (by omega)
  rwa [Nat.div_add_mod] at h

end FourRoute.Ten.Tree
end
