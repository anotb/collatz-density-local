module

public import Level.Count.Header.HeaderCheck

/-!
# From cyclic bitsets to bounded inverse words

At each split the largest exponent is either skipped or taken. Taking
it rotates the set of possible residues by its weighted contribution.
A set bit gives a decreasing list of marked positions.  The list is
realized at precision 100, where the numerator bound makes equality of
residues an equality of natural numbers.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact
open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

def Bounded (r B : ℕ) : Prop :=
  ∀ x : ℕ, ¬3 ∣ x → ∃ w : BWord, w.length ≤ 91 ∧ ones w = r ∧
    numerator w ≡ x [MOD 3^14] ∧ numerator w ≤ B

def Q : ℕ := 3 ^ 14

def rotate (v x : ℕ) : ℕ :=
  let a := v % Q
  (x <<< a) &&& ((1 <<< Q) - 1) ||| (x >>> (Q - a))

/-- No budget is needed when even the largest allowed value fits. -/
def unrestricted : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 1
  | 0, _+1, _ => 0
  | d+1, r+1, a =>
    unrestricted d (r+1) a ||| rotate (a * 2 ^ d) (unrestricted d r (a * 3))

/-- Price of taking the r largest exponents below d when r ≤ d. -/
def price : ℕ → ℕ → ℕ
  | _, 0 => 0
  | d, r+1 => 2 ^ (d-1) + 3 * price (d-1) r

/-- Spend at most k marks on a high prefix until all lower choices fit.
Pruning can remove witnesses, but never introduces an invalid one. -/
def search : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | _, 0, _, _, _ => 1
  | 0, _+1, _, _, _ => 0
  | d+1, r+1, a, b, k =>
    if a * price (d+1) (r+1) ≤ b then unrestricted (d+1) (r+1) a
    else
      let v := a * 2 ^ d
      let s := search d (r+1) a b k
      if k = 0 ∨ b < v then s
      else s ||| rotate v (search d r (a * 3) (b - v) (k-1))

/-- A mask containing only multiples of three. -/
def thirds : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let x := thirds n
    let p := 3 ^ (n+1)
    x ||| (x <<< p) ||| (x <<< (2 * p))

def complete (bits : ℕ) : Bool :=
  decide ((bits ||| thirds 13) = (1 <<< Q) - 1)

variable {v x i d r a b k : ℕ}

private theorem rotated (h : (rotate v x).testBit i = true) :
    ∃ j, x.testBit j = true ∧ v + j ≡ i [MOD Q] := by
  simp only [rotate, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    Nat.testBit_shiftLeft, decide_eq_true_eq, Nat.testBit_shiftRight] at h
  rcases h with h | h
  · refine ⟨_, h.1.2, ((Nat.mod_modEq v Q).symm.add_right _).trans ?_⟩
    rw [Nat.add_sub_of_le h.1.1]
  · refine ⟨_, h, ((Nat.mod_modEq v Q).symm.add_right _).trans ?_⟩
    rw [← add_assoc, Nat.add_sub_of_le (Nat.mod_lt v (by decide : 0 < Q)).le,
      Nat.modulus_add_modEq_iff]

private theorem third (h : (thirds k).testBit i = true) : 3 ∣ i := by
  induction k generalizing i with
  | zero =>
    rw [thirds, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rw [h]
    exact dvd_zero 3
  | succ k ih =>
    have hp : 3 ∣ 3 ^ (k+1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
    simp only [thirds, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact ih h
    · simpa only [Nat.add_sub_of_le h.1] using dvd_add hp (ih h.2)
    · simpa only [Nat.add_sub_of_le h.1] using dvd_add (dvd_mul_of_dvd_right hp 2) (ih h.2)

private theorem bit_of_complete (hc : complete b = true) (hx : ¬3 ∣ x) :
    b.testBit (x % Q) = true := by
  have h : (b ||| thirds 13) = (1 <<< Q) - 1 := of_decide_eq_true hc
  have he := congrArg (fun z : ℕ => z.testBit (x % Q)) h
  simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true (Nat.mod_lt x (by decide : 0 < Q)), Bool.or_eq_true] at he
  exact he.resolve_right (fun ht => hx (((Nat.mod_modEq x Q).dvd_iff
    (by decide : 3 ∣ Q)).mp (third ht)))

private theorem weaken {s : List ℕ} (h : Header.valid d s = true) :
    Header.valid (d + 1) s = true := by
  cases s with
  | nil => rfl
  | cons t ts =>
    simp only [Header.valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨Nat.lt_succ_of_lt h.1, h.2⟩

private theorem price_mono {e : ℕ} (h : d ≤ e) : price d r ≤ price e r := by
  induction r generalizing d e with
  | zero => simp [price]
  | succ r ih =>
    rw [price, price]
    have ht := Nat.sub_le_sub_right h 1
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) ht) (Nat.mul_le_mul_left _ (ih ht))

private theorem value_le {s : List ℕ} (h : Header.valid d s = true) :
    Header.value s ≤ price d s.length := by
  induction s generalizing d with
  | nil => simp [Header.value, price]
  | cons t ts ih =>
    simp only [Header.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht : t ≤ d - 1 := by omega
    rw [Header.value, List.length_cons, price]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) ht)
      (Nat.mul_le_mul_left _ ((ih h.2).trans (price_mono ht)))

private theorem unrestricted_sound (h : (unrestricted d r a).testBit i = true) :
    ∃ s, Header.valid d s = true ∧ s.length = r ∧ a * Header.value s ≡ i [MOD Q] := by
  induction d generalizing r a i with
  | zero =>
    cases r with
    | zero =>
      rw [unrestricted, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨[], rfl, rfl, by rw [Header.value, mul_zero, h]⟩
    | succ r => simp [unrestricted] at h
  | succ d ih =>
    cases r with
    | zero =>
      rw [unrestricted, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨[], rfl, rfl, by rw [Header.value, mul_zero, h]⟩
    | succ r =>
      rw [unrestricted, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨s, hs, hr, hm⟩ := ih h
        exact ⟨s, weaken hs, hr, hm⟩
      · obtain ⟨j, hj, hv⟩ := rotated h
        obtain ⟨s, hs, hr, hm⟩ := ih hj
        refine ⟨d :: s, by simp [Header.valid, hs], by simp [hr], ?_⟩
        rw [Header.value, mul_add, ← mul_assoc]
        exact (hm.add_left _).trans hv

theorem full_of_complete (hc : complete (unrestricted d r 1) = true) :
    Header.Full d r 14 := by
  intro x hx
  obtain ⟨s, hs, hr, hm⟩ := unrestricted_sound (bit_of_complete hc hx)
  rw [one_mul] at hm
  have hw := Header.realize_list s hs 14
  rw [hr] at hw
  exact hw.congr (hm.trans (Nat.mod_modEq x Q))

private theorem search_sound (h : (search d r a b k).testBit i = true) :
    ∃ s, Header.valid d s = true ∧ s.length = r ∧
      a * Header.value s ≡ i [MOD Q] ∧ a * Header.value s ≤ b := by
  induction d generalizing r a b k i with
  | zero =>
    cases r with
    | zero =>
      rw [search, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨[], rfl, rfl, by rw [Header.value, mul_zero, h], by simp [Header.value]⟩
    | succ r => simp [search] at h
  | succ d ih =>
    cases r with
    | zero =>
      rw [search, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨[], rfl, rfl, by rw [Header.value, mul_zero, h], by simp [Header.value]⟩
    | succ r =>
      rw [search] at h
      split at h
      · rename_i hp
        obtain ⟨s, hs, hr, hm⟩ := unrestricted_sound h
        have hl := value_le hs
        rw [hr] at hl
        exact ⟨s, hs, hr, hm, (Nat.mul_le_mul_left a hl).trans hp⟩
      · dsimp only at h
        split at h
        · obtain ⟨s, hs, hr, hm, hb⟩ := ih h
          exact ⟨s, weaken hs, hr, hm, hb⟩
        · rename_i ht
          rw [Nat.testBit_or, Bool.or_eq_true] at h
          rcases h with h | h
          · obtain ⟨s, hs, hr, hm, hb⟩ := ih h
            exact ⟨s, weaken hs, hr, hm, hb⟩
          · obtain ⟨j, hj, hv⟩ := rotated h
            obtain ⟨s, hs, hr, hm, hb⟩ := ih hj
            refine ⟨d :: s, by simp [Header.valid, hs], by simp [hr], ?_⟩
            rw [Header.value, mul_add, ← mul_assoc]
            exact ⟨(hm.add_left _).trans hv, by omega⟩

theorem exact_of_complete (hd : d ≤ 91) (hr : r ≤ 13) (hb : b < 3 ^ 100)
    (hc : complete (search d r 1 b k) = true) :
    ∀ x : ℕ, ¬3 ∣ x → ∃ w : BWord, w.length = d ∧ ones w = r ∧
      numerator w ≡ x [MOD 3 ^ 14] ∧ numerator w ≤ b := by
  intro x hx
  obtain ⟨s, hs, hl, hm, hp⟩ := search_sound (bit_of_complete hc hx)
  rw [one_mul] at hm hp
  obtain ⟨w, hw, ho, he⟩ := Header.realize_list s hs 100
  rw [hl] at ho
  have hn : numerator w ≤ 3 ^ ones w * 2 ^ w.length :=
    (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _
      (show 0 < 2 ^ ones w by positivity)).trans (numerator_bound w))
  rw [ho, hw] at hn
  have hu : numerator w < 3 ^ 100 :=
    (hn.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr)
      (Nat.pow_le_pow_right (by decide) hd))).trans_lt (by decide)
  have eq := he.eq_of_lt_of_lt hu (hp.trans_lt hb)
  refine ⟨w, hw, ho, ?_, eq.le.trans hp⟩
  rw [eq]
  exact hm.trans (Nat.mod_modEq x Q)

theorem bounded_of_complete (hd : d ≤ 91) (hr : r ≤ 13) (hb : b < 3 ^ 100)
    (hc : complete (search d r 1 b k) = true) : Bounded r b := by
  intro x hx
  obtain ⟨w, hw, h⟩ := exact_of_complete hd hr hb hc x hx
  exact ⟨w, hw.le.trans hd, h⟩

set_option maxRecDepth 8192 in
theorem full60 : Header.Full 60 6 14 :=
  full_of_complete (by decide +kernel)

end CollatzLocal.Narrow.Compact
end
