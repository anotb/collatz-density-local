module
public import PlusCount

/-!
# Retaining the exact root price

Using the rational price before rounding to a power of two permits a
non-dyadic endpoint. The same proof works for any exponent and root
factor admitted by a certificate.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Five Rise

set_option maxHeartbeats 800000

variable {m n f k B C z v P N : ℕ} {p : Prices m n}

def rootCharge (m n f : ℕ) := 8192^m*f^n*16^m

theorem Certificate.unrounded (t : Certificate p f) (N : ℕ) (h : 2^18 ≤ N) :
    3^m*N^m ≤ rootCharge m n f * (clockBand N).card^n := by
  obtain ⟨w,law⟩ := t
  obtain ⟨A,ha,hg⟩ := law.grow (band_path N) (by decide) law.bound
    (show Active 1 5 ∧ 0 < (family N 5).card from ⟨start,family_pos start (by omega)⟩)
  have wt : 0 < w 1 5 := law.tip
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < w 1 5 ^ n)
  calc
    _ = (3*N)^m * w 1 5 ^ n := by rw [mul_pow]
    _ ≤ 8192^m * (f * w 1 5)^n * 16^m * A.card^n := hg
    _ = rootCharge m n f * A.card^n * w 1 5 ^ n := by unfold rootCharge; rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (ha.apart.count ha.good) n))

theorem Certificate.exact_range (t : Certificate p f) (hn : 0 < n)
    (he : n = m+k) (hp : 18 ≤ P) (hc : N^k * rootCharge m n f ≤ 3^m * 2^(n*P)) :
    ⌊(1/2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply floor_of_count hp
  intro h
  apply (Nat.pow_le_pow_iff_left hn.ne').mp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^m)
  calc
    3^m*N^n = N^k*(3^m*N^m) := by rw [he,pow_add]; ring
    _ ≤ N^k*(rootCharge m n f * (clockBand N).card^n) :=
      Nat.mul_le_mul_left _ (t.unrounded N h)
    _ = N^k*rootCharge m n f*(clockBand N).card^n := by rw [mul_assoc]
    _ ≤ 3^m*2^(n*P)*(clockBand N).card^n := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [Nat.mul_comm n P,pow_mul,mul_assoc,mul_pow]

theorem Certificate.scaled_range (t : Certificate p f) (hn : 0 < n)
    (he : n = m+k) (hp : 18 ≤ P) (hv : 0 < v) (hb : C+B*k ≤ n*P)
    (hc : z^k * rootCharge m n f ≤ v^k*3^m*2^C) (hx : v*N ≤ z*2^B) :
    ⌊(1/2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply t.exact_range hn he hp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < v^k)
  calc
    _ = (v*N)^k*rootCharge m n f := by rw [mul_pow,mul_assoc]
    _ ≤ (z*2^B)^k*rootCharge m n f := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx k)
    _ = z^k*rootCharge m n f*2^(B*k) := by rw [mul_pow,pow_mul,mul_right_comm]
    _ ≤ v^k*3^m*2^C*2^(B*k) := Nat.mul_le_mul_right _ hc
    _ = v^k*(3^m*2^(C+B*k)) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))

#print axioms Certificate.unrounded
#print axioms Certificate.exact_range
#print axioms Certificate.scaled_range
end CollatzLocal.Narrow.RangePlus
end
