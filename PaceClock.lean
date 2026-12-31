module

public import RenewAntichain
import all RiseClock

/-!
# A clock with five halvings per pair of odd departures

Store the unused half-halvings as c. Rounding c up to whole halvings
preserves the shifted-height bound and the increasing rank. The extra
inequality on the unrounded credit yields an odd-step bound of 10h/9
for a receiver below 2^h, by the small integer estimate 3^10 ≤ 2^16.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew.Fast

open Rise FourRoute FourRoute.Ten.Tree

def reserve (c : ℕ) := (c+1)/2

def Running (c y : ℕ) : Prop :=
  c ≤ 26 ∧ 1 < y ∧ Odd y ∧ ∃ r E : ℕ, Trace 1 y r E ∧ 5*r+c+2 ≤ 2*E ∧
    2^E + 2*3^r*2^reserve c ≤ 2*3^r*y

variable {c y z d e : ℕ}

theorem start : Running 1 5 :=
  ⟨by decide, by decide, ⟨2,rfl⟩,1,4,(Trace.refl (by decide : 0 < 1)).letter
    (by decide : 1 ≤ 4) ⟨2,rfl⟩ rfl,by decide,by decide⟩

theorem Running.active (h : Running c y) : Active (reserve c) y := by
  obtain ⟨hc,hy,ho,r,E,ht,he,hg⟩ := h
  exact ⟨by unfold reserve; omega,hy,ho,r,E,ht,by unfold reserve; omega,hg⟩

theorem Running.rise (h : Running c y) : Running (min 26 (c+4)) (4*y+1) := by
  obtain ⟨_,hy,ho,r,E,ht,he,hg⟩ := h
  refine ⟨min_le_left .., by omega, Nat.odd_iff.mpr (by omega), r, E+2,
    Rise.shift_trace ht hy ho, by omega, ?_⟩
  have hp : 2^reserve (min 26 (c+4)) ≤ 2^reserve c * 4 := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold reserve; omega)
  rw [pow_add, show (2:ℕ)^2 = 4 by decide]
  calc
    _ ≤ 2^E*4 + 2*3^r*(2^reserve c*4) := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hp)
    _ = (2^E + 2*3^r*2^reserve c)*4 := by ring
    _ ≤ 2*3^r*y*4 := Nat.mul_le_mul_right _ hg
    _ ≤ 2*3^r*(4*y+1) := by
      rw [mul_assoc (2*3^r), mul_comm y]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem side (h : Running c y) (hc : 1 ≤ reserve c) (hd : d ≤ 26)
    (he : 1 ≤ e) (hw : reserve d+2 ≤ reserve c+e) (htime : d+5 ≤ c+2*e)
    (hz : 3*z+1 = 2^e*y) : Running d z := by
  have hy : 2 < y := (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans_lt h.active.tall
  obtain ⟨_,_,_,r,E,ht,hs,hg⟩ := h
  have hdiv : 2 ∣ 2^e*y :=
    (dvd_pow_self 2 (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
  have hodd : Odd z := Nat.odd_iff.mpr (by omega)
  have hlarge : 1 < z := by
    have := Nat.mul_le_mul_right y (show 2 ≤ 2^e from Nat.pow_le_pow_right (by decide : 0 < 2) he)
    omega
  refine ⟨hd,hlarge,hodd,r+1,E+e,ht.letter he hodd hz,by omega,?_⟩
  have h₁ : 2^E * 2^e + 2*3^r * (2^reserve c * 2^e) ≤ 2*3^r * (3*z+1) := by
    rw [hz, mul_comm (2^e) y, ← mul_assoc, ← mul_assoc]
    simpa only [Nat.add_mul, mul_assoc] using Nat.mul_le_mul_right (2^e) hg
  have h₂ : 1 + 3 * 2^reserve d ≤ 2^reserve c * 2^e := by
    have hp : 4 * 2^reserve d ≤ 2^reserve c * 2^e := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.two_pow_pos (reserve d)
    omega
  rw [pow_add, pow_succ]
  linarith only [h₁, Nat.mul_le_mul_left (2*3^r) h₂]

theorem Running.one (h : Running c y) (hc : 1 ≤ c) (hy : y % 3 = 1) :
    Running (c-1) (child y 2) :=
  side h (by unfold reserve; omega) (by have := h.1; omega) (by decide)
    (by unfold reserve; omega) (by omega) (relation_one hy)

theorem Running.two (h : Running c y) (hc : 3 ≤ c) (hy : y % 3 = 2) :
    Running (c-3) (child y 1) :=
  side h (by unfold reserve; omega) (by have := h.1; omega) (by decide)
    (by unfold reserve; omega) (by omega) (relation_two hy)

private theorem rank_mono (y : ℕ) (h : d ≤ c) : rank c y ≤ rank d y :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 13-c ≤ 13-d))

theorem Running.rank_rise (h : Running c y) :
    rank (reserve c) y < rank (reserve (min 26 (c+4))) (4*y+1) :=
  h.active.rank_rise.trans_le (rank_mono _ (by unfold reserve; omega))

theorem Running.rank_one (h : Running c y) (hc : 1 ≤ c) (hy : y % 3 = 1) :
    rank (reserve c) y < rank (reserve (c-1)) (child y 2) :=
  (h.active.rank_one (by unfold reserve; omega) hy).trans_le
    (rank_mono _ (by unfold reserve; omega))

theorem Running.rank_two (h : Running c y) (hc : 3 ≤ c) (hy : y % 3 = 2) :
    rank (reserve c) y < rank (reserve (c-3)) (child y 1) :=
  (h.active.rank_two (by unfold reserve; omega) hy).trans_le
    (rank_mono _ (by unfold reserve; omega))

theorem Running.clock (h : Running c y) {H : ℕ} (hu : y < 2^H) :
    ∃ r : ℕ, collatzAccel^[r] y = 1 ∧ 9*r ≤ 10*H := by
  obtain ⟨_,_,ho,r,E,ht,he,hg⟩ := h
  refine ⟨r,ht.accel odd_one ho,?_⟩
  have hl : 2^E ≤ 2*3^r*2^H :=
    ((Nat.le_add_right ..).trans hg).trans (Nat.mul_le_mul_left _ hu.le)
  have hc : 2^(25*r+10) ≤ 2^(16*r+10*H+10) := by
    calc
      _ ≤ 2^(10*E) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^E)^10 := by rw [Nat.mul_comm 10 E,pow_mul]
      _ ≤ (2*3^r*2^H)^10 := Nat.pow_le_pow_left hl 10
      _ = (3^10)^r * (2^H)^10 * 2^10 := by
        rw [mul_pow,mul_pow,← pow_mul 3 r 10,Nat.mul_comm r 10,pow_mul 3 10 r]
        ring
      _ ≤ (2^16)^r * (2^H)^10 * 2^10 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (by decide : 3^10 ≤ 2^16) r))
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm H 10]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  omega

#print axioms Running.rise
#print axioms Running.one
#print axioms Running.two
#print axioms Running.rank_rise
#print axioms Running.rank_one
#print axioms Running.rank_two
#print axioms Running.clock
end CollatzLocal.Narrow.Renew.Fast
end
