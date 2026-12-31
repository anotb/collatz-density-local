module
public import CloseBand

/-!
# Two landings when the next sibling is a multiple of three

Let u=4y+1 be below N. Unless the later siblings already yield a
landing, y is 2 modulo three and 3u ≤ N ≤ 4u+1. There is always one
landing after an inverse exponent 5, and a second after two exponents
summing to 6. The latter pair is chosen by y modulo nine.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Close
open Rise FourRoute FourRoute.Ten.Tree Finset Five Sprout Sprout.Square
open CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1200000
variable {c y N z e f u F p : ℕ}

private theorem terminal (h : Active c y) (ho : Odd z) (ht : Trace y z p F)
    (he : 2*p+1 ≤ F) (hg : 2^F*(y-1) ≤ 3^p*(z-1))
    (hl : N < 3*z) (hu : z < N) (hz : 1 < z) : z ∈ family N y := by
  obtain ⟨_,_,hy,r,E,a,b,g⟩ := h
  have lower : 2^E ≤ 2*3^r*(y-1) := by
    have := Nat.mul_le_mul_left (2*3^r) (show 1 ≤ 2^c from Nat.one_le_two_pow)
    rw [Nat.mul_sub]
    omega
  have paced : Paced z := by
    refine ⟨hz,ho,r+p,E+F,a.trans ht,by omega,?_⟩
    calc
      2^(E+F) = 2^E * 2^F := pow_add _ _ _
      _ ≤ (2*3^r*(y-1))*2^F := Nat.mul_le_mul_right _ lower
      _ = 2*3^r*(2^F*(y-1)) := by rw [mul_assoc,mul_comm (y-1)]
      _ ≤ 2*3^r*(3^p*(z-1)) := Nat.mul_le_mul_left _ hg
      _ = _ := by rw [pow_add]; simp only [mul_assoc]
  exact mem_family.mpr ⟨paced.mem_band hl hu,p,0,ht.accel hy ho⟩

private theorem odd_letter (he : 1 ≤ e) (heq : 3*z+1 = 2^e*y) : Odd z := by
  have hdiv : 2 ∣ 2^e*y :=
    (dvd_pow_self 2 (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
  exact Nat.odd_iff.mpr (by omega)

private theorem pair (hy : 0 < y) (he : 1 ≤ e) (hf : 1 ≤ f) (sum : e+f=6)
    (h₁ : 3*u+1 = 2^e*y) (h₂ : 3*z+1 = 2^f*u) : Trace y z 2 6 ∧ Odd z := by
  have a := odd_letter he h₁
  have b := odd_letter hf h₂
  have w := ((Trace.refl hy).letter he a h₁).letter hf b h₂
  rw [Nat.zero_add e,sum] at w
  exact ⟨w,b⟩

private theorem second (h : Active c y) (hy : y%3 = 2)
    (hl : 12*y+3 ≤ N) (hu : N ≤ 16*y+5) :
    ∃ z ∈ family N y, z < (32*y-1)/3 := by
  have h₀ : 5 ≤ y := by have := h.2.1; have := Nat.odd_iff.mp h.2.2.1; omega
  have choose (z : ℕ) (wh : Trace y z 2 6 ∧ Odd z) (low : 64*y ≤ 9*z+35)
      (high : 9*z+5 ≤ 64*y) : ∃ z ∈ family N y, z < (32*y-1)/3 :=
    ⟨z,terminal h wh.2 wh.1 (by decide) (by omega) (by omega) (by omega) (by omega),by omega⟩
  rcases show y%9=2 ∨ y%9=5 ∨ y%9=8 by omega with a | a | a
  · exact choose ((64*y-11)/9)
      (pair (y:=y) (u:=(8*y-1)/3) (e:=3) (f:=3) (by omega) (by decide) (by decide)
        (by decide) (by omega) (by omega)) (by omega) (by omega)
  · exact choose ((64*y-5)/9)
      (pair (y:=y) (u:=(32*y-1)/3) (e:=5) (f:=1) (by omega) (by decide) (by decide)
        (by decide) (by omega) (by omega)) (by omega) (by omega)
  · exact choose ((64*y-35)/9)
      (pair (y:=y) (u:=(2*y-1)/3) (e:=1) (f:=5) (by omega) (by decide) (by decide)
        (by decide) (by omega) (by omega)) (by omega) (by omega)

theorem two_starts (h : Active c y) (hy : y%3 = 2)
    (hl : 12*y+3 ≤ N) (hu : N ≤ 16*y+5) : 2 ≤ (family N y).card := by
  have h₀ := h.2.1
  have he : 3*((32*y-1)/3)+1 = 2^5*y := by omega
  have ho := odd_letter (by decide) he
  have ht := (Trace.refl h.2.2.1.pos).letter (by decide : 1 ≤ 5) ho he
  have a := terminal h ho ht (by decide) (by omega)
    (by omega : N < 3*((32*y-1)/3)) (by omega) (by omega)
  obtain ⟨z,hz,hz'⟩ := second h hy hl hu
  calc
    2 = ({z,(32*y-1)/3} : Finset ℕ).card := by simp [hz'.ne]
    _ ≤ _ := card_le_card (by
      intro x hx
      rcases mem_insert.mp hx with he | he
      · exact he.symm ▸ hz
      · exact (mem_singleton.mp he).symm ▸ a)

theorem alternative (h : Active c y) (hn : 4*y+1 < N) :
    0 < (family N (4*y+1)).card ∨
    (2 ≤ (family N y).card ∧ 3*N ≤ 16*(3*y+1)) := by
  have hy := h.2.1
  by_cases later : 4*(4*y+1)+1 < N
  · exact Or.inl (family_close h.rise (by omega) later)
  by_cases early : N < 3*(4*y+1)
  · exact Or.inl (card_pos.mpr ⟨4*y+1,mem_family.mpr
      ⟨(h.rise.paced (by omega)).mem_band early hn,0,0,rfl⟩⟩)
  rcases show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega with hm | hm | hm
  · have hz : (4*(4*y+1)+1)%3 = 2 := by omega
    have he := relation_two hz
    have a := h.rise.rise.two (by omega) hz
    refine Or.inl (card_pos.mpr ⟨child (4*(4*y+1)+1) 1,mem_family.mpr ⟨?_,1,1,?_⟩⟩)
    · exact (a.paced (by omega)).mem_band (by omega) (by omega)
    exact Renew.step_two h.rise.rise.2.2.1 hz
  · have s : Letter (4*y+1) 3 ((32*y+7)/3) := ⟨by decide, by omega⟩
    refine Or.inl (card_pos.mpr ⟨(32*y+7)/3,mem_family.mpr ⟨?_,1,0,?_⟩⟩)
    · exact ((h.rise.paced (by omega)).advance s).mem_band (by omega) (by omega)
    exact s.parent h.rise.2.2.1
  exact Or.inr ⟨two_starts h hm (by omega) (by omega),by omega⟩

theorem available (h : Active c y) (hn : 4*y+1 < N) : 0 < (family N y).card := by
  rcases alternative h hn with a|a
  · exact a.trans_le (rise_count N _)
  exact (by decide : 0 < 2).trans_le a.1

#print axioms two_starts
#print axioms alternative
#print axioms available
end CollatzLocal.Narrow.RangePlus.Close
end
