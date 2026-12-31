module
public import FinalCount
public import BandScale
public import PlusPool

/-! Interpolation from the exact entrance and terminal prices. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Close
open Five Rise

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1000000

variable {m n f b k B C P v z N : ℕ} {p : Prices m n}

structure Sharp (p : Prices m n) (f b : ℕ) : Prop where
  plan : Proof p f
  fare : Cheap p b
  positive : 0 < f

theorem Sharp.power (s : Sharp p f b) (hc : charge m n b ≤ baseCost m n f * 2^C)
    (N : ℕ) (h : 6 ≤ N) : N^m ≤ 2^C*(clockBand N).card^n := by
  have hpos := s.positive
  apply Nat.le_of_mul_le_mul_left _ (by unfold baseCost; positivity : 0 < baseCost m n f)
  exact (sharp_power s.fare s.plan N h).trans
    ((Nat.mul_le_mul_right _ hc).trans_eq (mul_assoc ..))

private theorem rounded_count (hp : 3 ≤ P)
    (hc : 6 ≤ N → N ≤ 2^P * (clockBand N).card) :
    ⌊(1/2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply clock_floor_of_large
  intro hN
  have hp' : 2^P ≤ N := by exact_mod_cast hN
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hg := hc (by omega)
  apply Nat.floor_le_of_le
  rw [one_div,inv_mul_le_iff₀ (by positivity : (0 : ℚ) < 2^P)]
  exact_mod_cast hg

theorem Sharp.exact (s : Sharp p f b) (hn : 0 < n) (he : n = m+k)
    (hp : 3 ≤ P) (hc : N^k * charge m n b ≤ baseCost m n f * 2^(n*P)) :
    ⌊(1/2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply rounded_count hp
  intro h
  have hpos := s.positive
  apply (Nat.pow_le_pow_iff_left hn.ne').mp
  apply Nat.le_of_mul_le_mul_left _ (by unfold baseCost; positivity : 0 < baseCost m n f)
  calc
    baseCost m n f*N^n = N^k*(baseCost m n f*N^m) := by
      rw [he,pow_add]; ring
    _ ≤ N^k*(charge m n b * (clockBand N).card^n) :=
      Nat.mul_le_mul_left _ (sharp_power s.fare s.plan N h)
    _ = N^k*charge m n b*(clockBand N).card^n := by rw [mul_assoc]
    _ ≤ baseCost m n f*2^(n*P)*(clockBand N).card^n := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [Nat.mul_comm n P,pow_mul,mul_assoc,mul_pow]

theorem Sharp.scaled (s : Sharp p f b) (hn : 0 < n)
    (he : n = m+k) (hp : 3 ≤ P) (hv : 0 < v) (hb : C+B*k ≤ n*P)
    (hc : z^k*charge m n b ≤ v^k*baseCost m n f*2^C) (hx : v*N ≤ z*2^B) :
    ⌊(1/2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply s.exact hn he hp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < v^k)
  calc
    _ = (v*N)^k*charge m n b := by rw [mul_pow,mul_assoc]
    _ ≤ (z*2^B)^k*charge m n b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx k)
    _ = z^k*charge m n b*2^(B*k) := by rw [mul_pow,pow_mul,mul_right_comm]
    _ ≤ v^k*baseCost m n f*2^C*2^(B*k) := Nat.mul_le_mul_right _ hc
    _ = v^k*(baseCost m n f*2^(C+B*k)) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))

theorem Sharp.finite_bound (s : Sharp p f b) (hn : 0 < n) (he : n = m+k)
    (hp : 3 ≤ P) (hb : C+B*k ≤ n*P) (hc : charge m n b ≤ baseCost m n f * 2^C)
    (hx : N ≤ 2^B) : ⌊(1/2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  refine s.scaled (v:=1) (z:=1) hn he hp (by decide) hb ?_ ?_
  · simpa only [one_pow,one_mul] using hc
  · simpa only [one_mul] using hx

theorem Sharp.of_mass {A : Finset ℕ} {t : ℕ → ℕ} {j : ℕ} (s : Sharp p f b)
    (hn : 0 < n) (he : n = m+k) (hb : C+B*k ≤ n*65536)
    (hc : charge m n b ≤ baseCost m n f * 2^C)
    (hs : Renew.Routes j A t) (hl : j+141000 ≤ B)
    (hp : 5 ≤ 6*(2^65416 : ℚ)*Renew.mass A t) : Renew.AllCutoffs := by
  intro N
  rcases le_total N (2^B) with h | h
  · exact s.finite_bound hn he (by decide) hb hc h
  apply rounded_count (by decide)
  intro _
  have hm := mass_bound hs ((Nat.pow_le_pow_right (by decide) hl).trans h)
  exact Pool.bound (D:=0) (J:=120) (by simpa only [pow_zero,one_mul] using hm) hp (by decide)

#print axioms Sharp.power
#print axioms Sharp.exact
#print axioms Sharp.scaled
#print axioms Sharp.finite_bound
#print axioms Sharp.of_mass
end CollatzLocal.Narrow.RangePlus.Close
end
