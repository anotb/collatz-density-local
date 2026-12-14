module

public import Level.Count.Word.Append

/-!
# Short upper headers in two fixed ternary classes

A packed word consists of a seven-bit prefix and five bytes. Each byte
acts affinely on the packed numerator of its suffix. A small integer
lookup table is checked against the literal word definition for all
256 bytes and 128 possible prefixes. The final checks expose the exact
number of ones, the residue and the numerator bound.
-/

@[expose] public section
namespace CollatzLocal.Narrow.High

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

/-- A numerator and an exact number of marks in the 47-bit window. -/
def Fits (k B x : ℕ) : Prop :=
  ∃ w : BWord, w.length = 47 ∧ ones w = 14 - k ∧
    numerator w ≡ x [MOD 3 ^ 15] ∧ numerator w ≤ B * 3 ^ 15

/-- A consecutive run in the progression u + q i, including i=a and excluding i=b. -/
def Block (k B q u a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → Fits k B (u + q * i)

namespace Byte

def word : ℕ → ℕ → BWord
  | 0, _ => []
  | n + 1, x => x.testBit n :: word n x

private theorem length_word (n x : ℕ) : (word n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word, List.length_cons, ih]

-- The low 13 bits give the numerator, the high 13 bits the power of three.
set_option linter.style.longLine false in
def table (x : ℕ) : ℕ :=
  (0xcd0e285117016445b4f45b2a64445ad5c5b287e16c9e2c1e6698445a84c5b273a16c991c1e655416c96941e64b207991840a2410445a4ec5b266216c95bc1e647c16c93341e63da0798e240a233816c91841e636e0798c740a22cc0798b9c0a229602889ec036260445a2ac5b25d216c937c1e63ec16c90f41e634a0798be40a22a816c8f441e62de0798a340a223c079895c0a220602887ac0361d016c8e241e629607989140a21f4079883c0a21be028868c03618807987ac0a219a02885fc03616402885b403615200d8524012140445a12c5b257216c91fc1e638c16c8f741e62ea0798a640a224816c8dc41e627e07988b40a21dc07987dc0a21a6028862c03617016c8ca41e623607987940a219407986bc0a215e028850c036128079862c0a213a028847c03610402884340360f200d83a40120e016c8be41e620607986d40a216407985fc0a212e028844c0360f8079856c0a210a02883bc0360d402883740360c200d82e40120b0079850c0a20f2028835c0360bc02883140360aa00d828401209802882e403609e00d825401208c00d823c012086004820c006080445a02c5b253216c90fc1e634c16c8e741e62aa07989640a220816c8cc41e623e07987b40a219c07986dc0a2166028852c03613016c8ba41e61f607986940a215407985bc0a211e028840c0360e8079852c0a20fa028837c0360c402883340360b200d82a40120a016c8ae41e61c607985d40a212407984fc0a20ee028834c0360b8079846c0a20ca02882bc036094028827403608200d81e4012070079840c0a20b2028825c03607c028821403606a00d818401205802881e403605e00d815401204c00d813c012046004810c00604016c8a641e61a607985540a2104079847c0a20ce02882cc03609807983ec0a20aa028823c03607402881f403606200d8164012050079838c0a209202881dc03605c028819403604a00d8104012038028816403603e00d80d401202c00d80bc012026004808c006020079834c0a2082028819c03604c028815403603a00d80c4012028028812403602e00d809401201c00d807c012016004804c006010028810403602600d807401201400d805c01200e004802c00600800d804c01200a004801c00600400480140060020018004002000 >>> (26 * x)) % 67108864

def test (n : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    decide (table i % 8192 = numerator (word n i)) &&
      decide (table i / 8192 = 3 ^ ones (word n i)) && test n i

private theorem test_ok {n i r : ℕ} (h : test n r = true) (hi : i < r) :
    table i % 8192 = numerator (word n i) ∧ table i / 8192 = 3 ^ ones (word n i) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [test, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases eq_or_ne i r with rfl | hne
    · exact h.1
    exact ih h.2 (by omega)

private theorem seven : test 7 (2 ^ 7) = true := by decide +kernel

private theorem eight : test 8 (2 ^ 8) = true := by decide +kernel

/-- The factor 2^128 keeps the power of three separate from the numerator. -/
private def packed (w : BWord) : ℕ := numerator w + 2 ^ 128 * 3 ^ ones w

private theorem packed_append (a w : BWord) :
    packed (a ++ w) = 2 ^ w.length * numerator a + 3 ^ ones a * packed w := by
  rw [packed, Joined.append_value, ones_append, pow_add, packed]
  ring

def prepend (n d x y : ℕ) : ℕ :=
  let t := table (x % 2 ^ n)
  2 ^ d * (t % 8192) + t / 8192 * y

private def Good (d y : ℕ) : Prop := ∃ w : BWord, w.length = d ∧ packed w = y

private theorem good_prepend {n d y : ℕ} (h : test n (2 ^ n) = true) (x : ℕ)
    (hw : Good d y) : Good (n + d) (prepend n d x y) := by
  obtain ⟨w,hl,rfl⟩ := hw
  obtain ⟨ht,hp⟩ := test_ok h (Nat.mod_lt x (by positivity))
  refine ⟨word n (x % 2 ^ n) ++ w, ?_, ?_⟩
  · rw [List.length_append, length_word, hl]
  rw [packed_append, hl]
  simp only [prepend, ht, hp]

def eval (x : ℕ) : ℕ :=
  let a := prepend 8 0 x (2 ^ 128)
  let b := prepend 8 8 (x >>> 8) a
  let c := prepend 8 16 (x >>> 16) b
  let d := prepend 8 24 (x >>> 24) c
  let e := prepend 8 32 (x >>> 32) d
  prepend 7 40 (x >>> 40) e

private theorem eval_good (x : ℕ) : Good 47 (eval x) := by
  have h₀ : Good 0 (2 ^ 128) := ⟨[], rfl, by simp [packed, ones, numerator]⟩
  have h₁ := good_prepend eight x h₀
  have h₂ := good_prepend eight (x >>> 8) h₁
  have h₃ := good_prepend eight (x >>> 16) h₂
  have h₄ := good_prepend eight (x >>> 24) h₃
  have h₅ := good_prepend eight (x >>> 32) h₄
  exact good_prepend seven (x >>> 40) h₅

private theorem small {w : BWord} (hl : w.length = 47) : numerator w < 2 ^ 128 := by
  have ho := (ones_le_length w).trans_eq hl
  have hb := numerator_bound w
  rw [hl] at hb
  have h : numerator w ≤ 3 ^ 47 * 2 ^ 47 :=
    (Nat.le_add_right _ _).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ ones w)).trans
        (hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ho))))
  exact h.trans_lt (by decide +kernel)

def item (k B x p : ℕ) : Bool :=
  let y := eval p
  decide (y / 2 ^ 128 = 3 ^ (14 - k)) &&
    decide (y % 2 ^ 128 % 3 ^ 15 = x % 3 ^ 15) && decide (y % 2 ^ 128 ≤ B * 3 ^ 15)

private theorem item_ok {k B x p : ℕ} (h : item k B x p = true) : Fits k B x := by
  obtain ⟨w,hl,he⟩ := eval_good p
  have hn := small hl
  simp only [item, Bool.and_eq_true, decide_eq_true_eq, ← he, packed,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn, Nat.add_mul_div_left _ _ (by positivity :
      0 < 2 ^ 128), Nat.div_eq_of_lt hn, zero_add] at h
  exact ⟨w, hl, Nat.pow_right_injective (by decide : 2 ≤ 3) h.1.1, h.1.2, h.2⟩

/-- Records occupy 48 bits. The unused top bit is discarded by the decoder. -/
def scan (k B q u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, a, p => item k B (u + q * a) (p % 2 ^ 48) &&
      scan k B q u n (a + 1) (p >>> 48)

theorem checked (k B q u a n p : ℕ) (h : scan k B q u n a p = true) :
    Block k B q u a (a + n) := by
  induction n generalizing a p with
  | zero => intro i hi hj; omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    intro i hi hj
    rcases eq_or_ne i a with rfl | hn
    · exact item_ok h.1
    exact ih (a+1) (p >>> 48) h.2 i (by omega) (by omega)

end Byte

theorem Block.join {k B q u a b c : ℕ}
    (ha : Block k B q u a b) (hb : Block k B q u b c) : Block k B q u a c := by
  intro i hi hj
  rcases lt_or_ge i b with h | h
  · exact ha i hi h
  exact hb i h hj

theorem Block.cover {k B p r u x : ℕ} (hb : Block k B (3 ^ p) u 0 (3 ^ r))
    (hp : p + r = 15) (hu : u < 3 ^ p) (hx : x ≡ u [MOD 3 ^ p]) : Fits k B x := by
  let i := x / 3 ^ p % 3 ^ r
  obtain ⟨w,hl,ho,he,hn⟩ := hb i (Nat.zero_le _) (Nat.mod_lt _ (by positivity))
  have hx' : x % 3 ^ p = u := Eq.trans hx (Nat.mod_eq_of_lt hu)
  have hv := ((Nat.mod_modEq (x / 3 ^ p) (3 ^ r)).mul_left' (3 ^ p)).add_left u
  have hh : u + 3 ^ p * (x / 3 ^ p) = x := by rw [← hx', Nat.mod_add_div]
  rw [← pow_add, hp, hh] at hv
  exact ⟨w, hl, ho, he.trans hv, hn⟩

end CollatzLocal.Narrow.High
end
