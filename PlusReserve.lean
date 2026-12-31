module
public import PlusStages
import all RiseClock

/-!
# A saved clock at every scale

Increasing the first threshold by two bits saves at least one more
halving. This pays for any accumulated difference between the rational
price of an odd departure and the comparison with powers of three.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Stretch
open Rise FourRoute FourRoute.Ten.Tree CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 40000
set_option maxHeartbeats 1000000

variable {u v r E c y d z e h s : ℕ}

def extra (h : ℕ) := (h+16648599)/33400000

theorem extra_covers (h : ℕ) : h ≤ 16751400+33400000*extra h := by
  unfold extra
  omega

private theorem threshold (ht : Trace 1 y r E) (hl : 2^(38433+2*s) ≤ y)
    (he : 5*r+2 ≤ 2*E) : 2*r+1+21001+s ≤ E := by
  have hc : 2^(1054*r+665*(38433+2*s)) ≤ 2^(665*E) := by
    calc
      _ = (2^1054)^r * (2^(38433+2*s))^665 := by
        rw [pow_add,pow_mul,Nat.mul_comm 665 (38433+2*s),pow_mul]
      _ ≤ (3^665)^r * y^665 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide +kernel : 2^1054 ≤ 3^665) r) (Nat.pow_le_pow_left hl 665)
      _ = (3^r*y)^665 := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 665 r]
      _ ≤ (2^E)^665 := Nat.pow_le_pow_left (by simpa only [mul_one] using lower_trace ht) 665
      _ = _ := by rw [Nat.mul_comm 665 E,pow_mul]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  omega

def Carry (s c y : ℕ) : Prop :=
  c ≤ 13 ∧ 1 < y ∧ Odd y ∧ ∃ r E : ℕ, Trace 1 y r E ∧ 2*r+1+c+21001+s ≤ E ∧
    2^E + 2*3^r*2^c ≤ 2*3^r*y

theorem promote (seed : Renew.Fast.Running c y) (hl : 2^(38433+2*s) ≤ y) : Carry s 0 y := by
  obtain ⟨_,hy,ho,r,E,ht,he,hg⟩ := seed
  refine ⟨by decide,hy,ho,r,E,ht,threshold ht hl (by omega),?_⟩
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le _))) _).trans hg

theorem Carry.active (a : Carry s c y) : Active c y := by
  obtain ⟨hc,hy,ho,r,E,ht,he,hg⟩ := a
  exact ⟨hc,hy,ho,r,E,ht,by omega,hg⟩

theorem Carry.rise (a : Carry s c y) : Carry s (min 13 (c+2)) (4*y+1) := by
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

private theorem side (a : Carry s c y) (hc : 1 ≤ c) (hd : d ≤ 13) (he : 1 ≤ e)
    (hw : d+2 ≤ c+e) (hz : 3*z+1 = 2^e*y) : Carry s d z := by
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

theorem Carry.one (a : Carry s c y) (hc : 1 ≤ c) (hy : y % 3 = 1) :
    Carry s c (child y 2) :=
  side a hc a.1 (by decide) (by omega) (relation_one hy)

theorem Carry.two (a : Carry s c y) (hc : 1 ≤ c) (hy : y % 3 = 2) :
    Carry s (c-1) (child y 1) :=
  side a hc (by have := a.1; omega) (by decide) (by omega) (relation_two hy)

/-- Each additional halving absorbs another 33.4 million bits of rounding loss. -/
theorem Carry.clock (a : Carry s c y) (hu : y < 2^(h+2)) (hh : h ≤ 16751400+33400000*s) :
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


theorem path (hh : h ≤ 16751400+33400000*s) :
    Walk (3*2^h) 1 (fun c y => Carry s c y ∧ y < 4*2^h) (Receiver h) := by
  refine ⟨fun _ _ a => a.1.active,?_,?_,?_,?_⟩
  · intro c y hs ht
    have hu : y < 2^(h+2) := by rw [pow_add,mul_comm]; exact hs.2
    exact ⟨hs.1.2.2.1,by omega,hu,hs.1.clock hu hh⟩
  · intro c y hs ht
    exact ⟨hs.1.rise,by omega⟩
  · intro c y hs ht hc hy
    have := Rise.relation_one hy
    exact ⟨hs.1.one hc hy,by omega⟩
  · intro c y hs ht hc hy
    have := Rise.relation_two hy
    exact ⟨hs.1.two hc hy,by omega⟩

#print axioms extra_covers
#print axioms promote
#print axioms Carry.active
#print axioms Carry.rise
#print axioms Carry.one
#print axioms Carry.two
#print axioms Carry.clock
#print axioms path
end CollatzLocal.Narrow.RangePlus.Stretch
end
