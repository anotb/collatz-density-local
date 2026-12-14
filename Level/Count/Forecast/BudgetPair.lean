module

public import Level.Count.Header.HeaderPacked

/-!
# Two correction rows for the 26-letter comparison

Store the quotients of the second row in adjacent blocks of width
262,144. A shift by an attained first quotient reads at most two such
blocks. The proof only uses the attained entries. No claim of exhaustiveness
of either dictionary is needed.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Pair

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

def Entry (c u : ℕ) : Prop :=
  ∃ w : BWord, w.length = 48 ∧ ones w = 14 ∧ numerator w = c + 3 ^ 15 * u

/-- A successful check returns the quotient plus one. Reserve zero for
discarded entries, so every input yields a sound subset of the dictionary. -/
def read (c u : ℕ) : ℕ :=
  let s := Header.decodePositions 64 14 u
  let x := Header.value s
  if Header.valid 48 s && decide (s.length = 14 ∧ x < 3 ^ 100 ∧ x = c + 3 ^ 15 * (x / 3 ^ 15))
  then x / 3 ^ 15 + 1
  else 0

theorem read_ok {c u : ℕ} (h : 0 < read c u) :
    ∃ a, Entry c a ∧ read c u = a + 1 := by
  unfold read at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i ht
    rw [ite_eq_left ht]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hv, hs, hx, he⟩ := ht
    obtain ⟨w, hw, ho, hm⟩ := Header.realize_list _ hv 100
    rw [hs] at ho
    have hn := numerator_bound w
    rw [ho, hw] at hn
    have hl : numerator w < 3 ^ 100 := by omega
    exact ⟨_, ⟨w, hw, ho, (hm.eq_of_lt_of_lt hl hx).trans he⟩, rfl⟩
  · omega

def width : ℕ := 262144

/-- The second quotient has one extra block of padding at the left. -/
def Stored (K B : ℕ) : Prop :=
  ∀ i, B.testBit i = true → ∃ v, Entry 105341 v ∧ v + width = K + i

def single (K u : ℕ) : ℕ :=
  let b := read 105341 u
  if 0 < b ∧ K + 1 ≤ b + width then 1 <<< (b + width - (K + 1)) else 0

def stripe (K : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, u => single K u ||| stripe K k (u >>> 84)

theorem Stored.add {K B C : ℕ} (h : Stored K B) (g : Stored K C) :
    Stored K (B ||| C) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (h i) (g i)

theorem empty (K : ℕ) : Stored K 0 := by
  intro i hi
  simp at hi

private theorem put (K u : ℕ) : Stored K (single K u) := by
  intro i hi
  unfold single at hi
  dsimp only at hi
  split at hi
  · rename_i ht
    obtain ⟨v, hv, he⟩ := read_ok ht.1
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
    exact ⟨v, hv, by omega⟩
  · simp at hi

theorem store (K k u : ℕ) : Stored K (stripe K k u) := by
  induction k generalizing u with
  | zero => exact empty K
  | succ k ih => exact (put K u).add (ih _)

theorem Stored.checked {K B : ℕ} (h : Stored K B) (C : ℕ) (he : B = C) :
    Stored K C := he ▸ h

theorem Stored.wide {K B C : ℕ} (h : Stored K B) (g : Stored (K + width) C) :
    Stored K (B ||| (C <<< width)) := by
  apply h.add
  intro i hi
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨v, hv, he⟩ := g _ hi.2
  exact ⟨v, hv, by omega⟩

def Sum (n : ℕ) : Prop := ∃ a b, Entry 1 a ∧ Entry 105341 b ∧ a + b = n

def Reach (L A : ℕ) : Prop := ∀ i, A.testBit i = true → Sum (L + i)

def line (L K B u : ℕ) : ℕ :=
  let a := read 1 u
  if 0 < a ∧ a + K ≤ L + width + 1 then B >>> (L + width + 1 - (a + K)) else 0

def batch (L K B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, u => line L K B u ||| batch L K B k (u >>> 84)

theorem Reach.add {L A B : ℕ} (h : Reach L A) (g : Reach L B) :
    Reach L (A ||| B) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (h i) (g i)

private theorem line_ok {K B : ℕ} (h : Stored K B) (L u : ℕ) :
    Reach L (line L K B u) := by
  intro i hi
  unfold line at hi
  dsimp only at hi
  split at hi
  · rename_i ht
    obtain ⟨a, ha, he⟩ := read_ok ht.1
    rw [Nat.testBit_shiftRight] at hi
    obtain ⟨b, hb, hb'⟩ := h _ hi
    exact ⟨a, b, ha, hb, by omega⟩
  · simp at hi

theorem useRows {K B : ℕ} (h : Stored K B) (L k u : ℕ) :
    Reach L (batch L K B k u) := by
  induction k generalizing u with
  | zero => intro i hi; simp [batch] at hi
  | succ k ih => exact (line_ok h L u).add (ih _)

def Interval (L d : ℕ) : Prop := ∀ n, L ≤ n → n < L + d → Sum n

theorem covers {L A : ℕ} (h : Reach L A) (d : ℕ)
    (hc : A &&& (2 ^ d - 1) = 2 ^ d - 1) : Interval L d := by
  intro n hn hu
  have hlt : n - L < d := by omega
  have ht := congrArg (fun z : ℕ => z.testBit (n - L)) hc
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hlt, Bool.and_true] at ht
  simpa only [Nat.add_sub_of_le hn] using h _ ht

theorem Interval.join {L d e : ℕ} (h : Interval L d) (g : Interval (L + d) e) :
    Interval L (d + e) := by
  intro n hn hu
  rcases lt_or_ge n (L + d) with ht | ht
  · exact h n hn ht
  exact g n ht (by omega)

theorem Sum.words {n : ℕ} (h : Sum n) :
    ∃ a b : BWord, a.length = 48 ∧ b.length = 48 ∧ ones a = 14 ∧ ones b = 14 ∧
      (∃ u, numerator a = 1 + 3 ^ 15 * u) ∧
      (∃ v, numerator b = 105341 + 3 ^ 15 * v) ∧
      numerator a + numerator b = 105342 + 3 ^ 15 * n := by
  obtain ⟨u, v, ⟨a, ha, ha', hx⟩, ⟨b, hb, hb', hy⟩, he⟩ := h
  exact ⟨a, b, ha, hb, ha', hb', ⟨u, hx⟩, ⟨v, hy⟩, by omega⟩

private theorem high_unit {z : ℕ} (hz : ¬3 ∣ z) (c : ℕ) :
    ∃ x : ℕ, ¬3 ∣ x ∧ 2 ^ 48 * x + (3 ^ 12 * c + 3 ^ 26) ≡
      2 ^ 289 * z [MOD 3 ^ 27] := by
  let a := 3 ^ 12 * c + 3 ^ 26
  have ha : 3 ∣ a := dvd_add (dvd_mul_of_dvd_left (by decide) _) (by decide)
  let b := 3 ^ 27 * a + 2 ^ 289 * z - a
  have hb : b + a ≡ 2 ^ 289 * z [MOD 3 ^ 27] := by
    unfold b
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.ModEq.modulus_mul_add
  have hu : ¬3 ∣ 2 ^ 289 * z := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    exact hz h
  have hb' : ¬3 ∣ b := fun h => hu
    ((hb.dvd_iff (by decide : 3 ∣ 3 ^ 27)).mp (dvd_add h ha))
  obtain ⟨e, _, he⟩ := Header.cycle 26 48 hb'
  exact ⟨2 ^ e, fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h),
    (he.add_right a).trans hb⟩

private theorem trailing (k : ℕ) :
    numerator (List.replicate k false) = 0 ∧ ones (List.replicate k false) = 0 := by
  induction k with
  | zero => simp [numerator]
  | succ k ih =>
    simp only [List.replicate_succ, numerator, ih.1]
    simpa [ones] using ih.2

private theorem attach (full : Header.Full 241 12 27) {z : ℕ}
    (hz : ¬3 ∣ z) (c : ℕ) :
    ∃ K : ℕ, ∀ {x : ℕ}, Entry c x → ∃ w : BWord,
      w.length = 192 + 289 ∧ ones w = 26 ∧
      numerator w + 2 ^ 192 * 3 ^ 26 * 1 ≡ 2 ^ (192+289) * z [MOD 3 ^ 27] ∧
      numerator w = 2 ^ 192 * (K + 3 ^ 27 * x) := by
  obtain ⟨r, hr, he⟩ := high_unit hz c
  obtain ⟨u, hu, ho, hm⟩ := full r hr
  let K := 2 ^ 48 * numerator u + 3 ^ 12 * c
  have hk : K + 3 ^ 26 ≡ 2 ^ 289 * z [MOD 3 ^ 27] := by
    unfold K
    rw [add_assoc]
    exact ((hm.mul_left _).add_right _).trans he
  refine ⟨K, ?_⟩
  intro x hx
  obtain ⟨v, hv, hv', hvn⟩ := hx
  let f := List.replicate 192 false
  have hf : numerator f = 0 ∧ ones f = 0 := trailing _
  let w := (u ++ v) ++ f
  have hlen : w.length = 192 + 289 := by
    unfold w f
    rw [List.length_append, List.length_append, List.length_replicate, hu, hv]
  have how : ones w = 26 := by
    rw [show ones w = ones u + ones v + ones f by simp [w, ones, add_assoc], ho, hv', hf.2]
  have hn : numerator w = 2 ^ 192 * (K + 3 ^ 27 * x) := by
    unfold w K
    rw [Joined.append_value, show f.length = 192 by rfl, hf.1, mul_zero, add_zero,
      Joined.append_value, hv, ho, hvn]
    rw [mul_add (3 ^ 12), ← add_assoc, ← mul_assoc (3 ^ 12), ← pow_add]
  refine ⟨w, hlen, how, ?_, hn⟩
  have hq : K + 3 ^ 27 * x ≡ K [MOD 3 ^ 27] := by
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add
  rw [hn, mul_one, ← mul_add, pow_add (2 : ℕ) 192 289, mul_assoc]
  exact ((hq.add_right _).trans hk).mul_left _

theorem correction_of_interval (hi : Interval 3670965 12669828)
    (full : Header.Full 241 12 27) (z : ℕ) (hz : ¬3 ∣ z) :
    ∃ H : ℕ, ∀ t ≤ 12669827, ∃ u v : BWord,
      u.length = 192 + 289 ∧ v.length = 192 + 289 ∧ ones u = 26 ∧ ones v = 26 ∧
      numerator u + 2 ^ 192 * 3 ^ 26 * 1 ≡ 2 ^ (192+289) * z [MOD 3 ^ 27] ∧
      numerator v + 2 ^ 192 * 3 ^ 26 * 1 ≡ 2 ^ (192+289) * z [MOD 3 ^ 27] ∧
      numerator u + numerator v = H + 2 ^ 192 * 3 ^ 27 * t := by
  obtain ⟨A, ha⟩ := attach full hz 1
  obtain ⟨B, hb⟩ := attach full hz 105341
  refine ⟨2 ^ 192 * (A + B + 3 ^ 27 * 3670965), ?_⟩
  intro t ht
  obtain ⟨a, b, ha', hb', he⟩ := hi (3670965 + t) (by omega) (by omega)
  obtain ⟨u, hu, ho, hu', hun⟩ := ha ha'
  obtain ⟨v, hv, hp, hv', hvn⟩ := hb hb'
  refine ⟨u, v, hu, hv, ho, hp, hu', hv', ?_⟩
  rw [hun, hvn]
  omega

end CollatzLocal.Narrow.Pair
end
