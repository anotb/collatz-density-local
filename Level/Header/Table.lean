module

public import Level.Header.Row

/-!
# Short representatives of units modulo 3¹¹

A record consists of a length followed by decreasing binary positions.
A shift of all positions by one covers the next power of two. Thus one
record certifies an interval of exponents. The records use base 256.
-/

@[expose] public section
namespace FourRoute.Wide

def Q : ℤ := 177147

def Fits (r D : ℕ) (u : ℤ) : Prop := ∃ v, Row r D v ∧ v ≡ u [ZMOD Q]

def Span (r D a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → Fits r D (2 ^ i)

theorem Span.join {r D a b c : ℕ} (p : Span r D a b) (q : Span r D b c) :
    Span r D a c := by
  intro i hlo hhi
  rcases lt_or_ge i b with h | h
  · exact p i hlo h
  · exact q i h hhi

/-- Little-endian blocks of 36 bytes. -/
def pack : List ℕ → ℕ
  | [] => 0
  | a :: xs => a + 2 ^ 288 * pack xs

namespace Table

def value : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, a => 2 ^ (a % 256) + 3 * value r (a / 256)

def ordered : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | r + 1, D, a => decide (a % 256 < D) && ordered r (a % 256) (a / 256)

theorem row {r D a : ℕ} (h : ordered r D a = true) :
    Row r D (value r a) := by
  induction r generalizing D a with
  | zero => exact Row.nil D
  | succ r ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [value, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact Row.cons h.1 (ih h.2)

/-- The running residue is 2 to the power i, reduced modulo Q. -/
def check (r D b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, i, _, _ => decide (b ≤ i)
  | k + 1, i, u, a =>
    let l := a % 256
    let p := a / 256
    decide (l ≤ D) && ordered r (D + 1 - l) p &&
    decide (value r p % 177147 = u) &&
    check r D b k (i+l) (u * 2 ^ l % 177147) (p / 256 ^ r)

private theorem reduce (w : ℕ) : (w : ℤ) ≡ ((w % 177147 : ℕ) : ℤ) [ZMOD Q] := by
  unfold Int.ModEq Q
  simp

private theorem sound {r D b k i u a : ℕ}
    (h : check r D b k i u a = true) (hu : (u : ℤ) ≡ 2 ^ i [ZMOD Q]) :
    Span r D i b := by
  induction k generalizing i u a with
  | zero =>
    simp only [check, decide_eq_true_eq] at h
    intro j hj hj'
    omega
  | succ k ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, ho⟩, hv⟩, hn⟩ := h
    apply Span.join (b := i + a % 256)
    · intro j hlo hhi
      have he := reduce (value r (a / 256))
      rw [hv] at he
      have hr := (row ho).shift (j-i)
      refine ⟨_, hr.raise (by omega), ?_⟩
      have hp := (he.trans hu).mul_right ((2 : ℤ) ^ (j-i))
      rwa [← pow_add, Nat.add_sub_cancel' hlo] at hp
    · apply ih hn
      refine (reduce _).symm.trans ?_
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      exact hu.mul_right _

theorem certificate (r D a b k t : ℕ)
    (h : check r D b k a (2 ^ a % 177147) t = true) :
    Span r D a b := by
  apply sound h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (reduce (2 ^ a)).symm

end Table
end FourRoute.Wide
end
