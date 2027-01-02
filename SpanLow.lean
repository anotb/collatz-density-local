module
public import Level.Five.GateNarrowHeaderCheck

/-! A 13-trit specialization of the cyclic bitset recurrence in
GateNarrowCompactProof. A set bit records a decreasing sequence of
exponents. The mask of multiples of three fills the unused labels. -/
@[expose] public section
namespace CollatzLocal.Fold.Header.SpanLow
open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

set_option maxRecDepth 12288
set_option maxHeartbeats 15000000

def Q : ℕ := 3 ^ 13

def rotate (v x : ℕ) : ℕ :=
  let a := v % Q
  (x <<< a) &&& ((1 <<< Q) - 1) ||| (x >>> (Q - a))

/-- No budget is needed when even the largest allowed value fits. -/
def unrestricted : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 1
  | 0, _+1, _ => 0
  | d+1, r+1, a =>
    unrestricted d (r+1) a ||| rotate (a * 2 ^ d) (unrestricted d r (a * 3))

/-- A mask containing only multiples of three. -/
def thirds : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let x := thirds n
    let p := 3 ^ (n+1)
    x ||| (x <<< p) ||| (x <<< (2 * p))

def complete (bits : ℕ) : Bool :=
  decide ((bits ||| thirds 12) = (1 <<< Q) - 1)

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
  have h : (b ||| thirds 12) = (1 <<< Q) - 1 := of_decide_eq_true hc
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
    Header.Full d r 13 := by
  intro x hx
  obtain ⟨s, hs, hr, hm⟩ := unrestricted_sound (bit_of_complete hc hx)
  rw [one_mul] at hm
  have hw := Header.realize_list s hs 13
  rw [hr] at hw
  exact hw.congr (hm.trans (Nat.mod_modEq x Q))

theorem seed5 : Full 74 5 13 := full_of_complete (by decide +kernel)

theorem seed4 : Full 144 4 13 := full_of_complete (by decide +kernel)

#print axioms seed5
#print axioms seed4

end CollatzLocal.Fold.Header.SpanLow
end
