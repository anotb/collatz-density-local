module

public import PlusGrowth
public import PaceGrowth
import all RiseClock

/-!
# Saving time before the nine-tenths stage

The initial fast tree saves 21001 halvings beyond twice the odd cost.
The second tree keeps that saving, spending only the 13 local credits.
All clock comparisons use rational bounds on the powers of three.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Rise FourRoute FourRoute.Ten.Tree CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 30000
set_option maxHeartbeats 900000

variable {u v r E c y d z e h : ℕ}

theorem lower_trace (ht : Trace u v r E) : 3^r*v ≤ 2^E*u := by
  induction ht with
  | refl => simp
  | @doubles v r E p d ih =>
    rw [Nat.add_comm E d, pow_add, mul_assoc, mul_left_comm (3 ^ r)]
    exact Nat.mul_le_mul_left _ ih
  | @letter v r E d t p hd ht he ih =>
    rw [Nat.add_comm E d, pow_add 2 d E, mul_assoc, pow_succ 3 r, mul_assoc]
    calc
      _ ≤ 3^r * (3*t+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = 2^d * (3^r*v) := by rw [he,mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ ih

private theorem threshold (ht : Trace 1 y r E) (hl : 2^38433 ≤ y)
    (he : 5*r+2 ≤ 2*E) : 2*r+1+21001 ≤ E := by
  have hc : 2^(1054*r+665*38433) ≤ 2^(665*E) := by
    calc
      _ = (2^1054)^r * (2^38433)^665 := by
        rw [pow_add,pow_mul,Nat.mul_comm 665 38433,pow_mul]
      _ ≤ (3^665)^r * y^665 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide +kernel : 2^1054 ≤ 3^665) r) (Nat.pow_le_pow_left hl 665)
      _ = (3^r*y)^665 := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 665 r]
      _ ≤ (2^E)^665 := Nat.pow_le_pow_left (by simpa only [mul_one] using lower_trace ht) 665
      _ = _ := by rw [Nat.mul_comm 665 E,pow_mul]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  omega

def Saved (c y : ℕ) : Prop :=
  c ≤ 13 ∧ 1 < y ∧ Odd y ∧ ∃ r E : ℕ, Trace 1 y r E ∧ 2*r+1+c+21001 ≤ E ∧
    2^E + 2*3^r*2^c ≤ 2*3^r*y

theorem promote (seed : Renew.Fast.Running c y) (hl : 2^38433 ≤ y) : Saved 0 y := by
  obtain ⟨_,hy,ho,r,E,ht,he,hg⟩ := seed
  refine ⟨by decide,hy,ho,r,E,ht,threshold ht hl (by omega),?_⟩
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le _))) _).trans hg

theorem Saved.active (a : Saved c y) : Active c y := by
  obtain ⟨hc,hy,ho,r,E,ht,he,hg⟩ := a
  exact ⟨hc,hy,ho,r,E,ht,by omega,hg⟩

theorem Saved.rise (a : Saved c y) : Saved (min 13 (c+2)) (4*y+1) := by
  obtain ⟨_,hy,ho,r,E,ht,he,hg⟩ := a
  refine ⟨min_le_left .., by omega, Nat.odd_iff.mpr (by omega), r, E+2,
    Rise.shift_trace ht hy ho, by omega, ?_⟩
  have hp : 2^min 13 (c+2) ≤ 2^c * 4 := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (min_le_right ..)
  rw [pow_add, show (2:ℕ)^2 = 4 by decide]
  calc
    _ ≤ 2^E*4 + 2*3^r*(2^c*4) := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hp)
    _ = (2^E + 2*3^r*2^c)*4 := by ring
    _ ≤ 2*3^r*y*4 := Nat.mul_le_mul_right _ hg
    _ ≤ 2*3^r*(4*y+1) := by
      rw [mul_assoc (2*3^r), mul_comm y]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem side (a : Saved c y) (hc : 1 ≤ c) (hd : d ≤ 13) (he : 1 ≤ e)
    (hw : d+2 ≤ c+e) (hz : 3*z+1 = 2^e*y) : Saved d z := by
  have hy : 2 < y := (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans_lt a.active.tall
  obtain ⟨_,_,_,r,E,ht,hs,hg⟩ := a
  have hdiv : 2 ∣ 2^e*y :=
    (dvd_pow_self 2 (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
  have hodd : Odd z := Nat.odd_iff.mpr (by omega)
  have hlarge : 1 < z := by
    have := Nat.mul_le_mul_right y (show 2 ≤ 2^e from Nat.pow_le_pow_right (by decide : 0 < 2) he)
    omega
  refine ⟨hd,hlarge,hodd,r+1,E+e,ht.letter he hodd hz,by omega,?_⟩
  have h₁ : 2^E * 2^e + 2*3^r * (2^c * 2^e) ≤ 2*3^r * (3*z+1) := by
    rw [hz, mul_comm (2^e) y, ← mul_assoc, ← mul_assoc]
    simpa only [Nat.add_mul, mul_assoc] using Nat.mul_le_mul_right (2^e) hg
  have h₂ : 1 + 3 * 2^d ≤ 2^c * 2^e := by
    have hp : 4 * 2^d ≤ 2^c * 2^e := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.two_pow_pos d
    omega
  rw [pow_add, pow_succ]
  linarith only [h₁, Nat.mul_le_mul_left (2*3^r) h₂]

theorem Saved.one (a : Saved c y) (hc : 1 ≤ c) (hy : y % 3 = 1) :
    Saved c (child y 2) :=
  side a hc a.1 (by decide) (by omega) (relation_one hy)

theorem Saved.two (a : Saved c y) (hc : 1 ≤ c) (hy : y % 3 = 2) :
    Saved (c-1) (child y 1) :=
  side a hc (by have := a.1; omega) (by decide) (by omega) (relation_two hy)

/-- The limit of 514142 keeps the rational rounding loss below half a bit. -/
theorem Saved.clock (a : Saved c y) (hu : y < 2^(h+2)) (hh : h ≤ 514142) :
    ∃ r, collatzAccel^[r] y = 1 ∧
      100000000*20999 + 41503751*r ≤ 100000000*h + 50000000 := by
  obtain ⟨_,_,ho,r,E,ht,he,hg⟩ := a
  refine ⟨r,ht.accel odd_one ho,?_⟩
  have hl : 2^E ≤ 2*3^r*2^(h+2) :=
    ((Nat.le_add_right ..).trans hg).trans (Nat.mul_le_mul_left _ hu.le)
  have hc : 2^(15601*E) ≤ 2^(24727*r+15601*(h+2)+15601) := by
    calc
      _ = (2^E)^15601 := by rw [Nat.mul_comm 15601 E,pow_mul]
      _ ≤ (2*3^r*2^(h+2))^15601 := Nat.pow_le_pow_left hl 15601
      _ = (3^15601)^r * (2^(h+2))^15601 * 2^15601 := by
        rw [mul_pow,mul_pow,← pow_mul 3 r 15601,Nat.mul_comm r 15601,pow_mul 3 15601 r]
        ring
      _ ≤ (2^24727)^r * (2^(h+2))^15601 * 2^15601 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (by decide +kernel : 3^15601 ≤ 2^24727) r))
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm (h+2) 15601]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  omega

#print axioms promote
#print axioms Saved.active
#print axioms Saved.rise
#print axioms Saved.one
#print axioms Saved.two
#print axioms Saved.clock
end CollatzLocal.Narrow.RangePlus
end
