module
public import FinalLetters
import all BandGap

/-! Three distinct starts in the gap and a fourth above the three-start limit. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Close
open Rise FourRoute FourRoute.Ten.Tree Finset Five Sprout Sprout.Square
open CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 2000000
variable {c y N z e f u F p : ℕ}

private theorem spare (h : Active c y) (hc : 1 ≤ c) (ho : Odd z) (ht : Trace y z p F)
    (he : 2*p+1 ≤ F) (hg : 2^F*(y-2) ≤ 3^p*(z-1))
    (hl : N < 3*z) (hu : z < N) (hz : 1 < z) : z ∈ family N y := by
  obtain ⟨_,_,hy,r,E,a,b,g⟩ := h
  have lower : 2^E ≤ 2*3^r*(y-2) := by
    have := Nat.mul_le_mul_left (2*3^r) (show 2 ≤ 2^c from Nat.pow_le_pow_right (by decide : 0 < 2) hc)
    rw [Nat.mul_sub]
    omega
  have paced : Paced z := by
    refine ⟨hz,ho,r+p,E+F,a.trans ht,by omega,?_⟩
    calc
      2^(E+F) = 2^E * 2^F := pow_add _ _ _
      _ ≤ (2*3^r*(y-2))*2^F := Nat.mul_le_mul_right _ lower
      _ = 2*3^r*(2^F*(y-2)) := by rw [mul_assoc,mul_comm (y-2)]
      _ ≤ 2*3^r*(3^p*(z-1)) := Nat.mul_le_mul_left _ hg
      _ = _ := by rw [pow_add]; simp only [mul_assoc]
  exact mem_family.mpr ⟨paced.mem_band hl hu,p,0,ht.accel hy ho⟩

private theorem short_second (h : Active c y) (hy : y%3 = 2)
    (hl : 12*y+3 ≤ N) (hu : N ≤ 16*y+5) :
    ∃ z ∈ family N y, 9*z < 64*y := by
  have h₀ : 5 ≤ y := by have := h.2.1; have := Nat.odd_iff.mp h.2.2.1; omega
  have choose (z : ℕ) (wh : Trace y z 2 6 ∧ Odd z) (low : 64*y ≤ 9*z+35)
      (high : 9*z+5 ≤ 64*y) : ∃ z ∈ family N y, 9*z < 64*y :=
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

theorem crowded (h : Active c y) (hc : 1 ≤ c) (hy : y%3=2)
    (hl : 12*y+3 ≤ N) (hu : N ≤ 16*y+5) :
    (3*N ≤ 13*(3*y+1) ∧ 3 ≤ (family N y).card) ∨ 4 ≤ (family N y).card := by
  have h₅ : 5 ≤ y := by have := h.2.1; have := Nat.odd_iff.mp h.2.2.1; omega
  let a := (32*y-1)/3
  have he : 3*a+1 = 2^5*y := by unfold a; omega
  have ho := odd_letter (by decide) he
  have ht := (Trace.refl h.2.2.1.pos).letter (by decide : 1 ≤ 5) ho he
  have ha : a ∈ family N y :=
    terminal h ho ht (by decide) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨b,hb,hb'⟩ := short_second h hy hl hu
  obtain ⟨d,⟨hd,od⟩,dl,du,dg⟩ := third_trace hy h₅
  have hd' : d ∈ family N y :=
    spare h hc od hd (by decide) dg (by omega) (by omega) (by omega)
  have sub : ({a,b,d} : Finset ℕ) ⊆ family N y := by
    intro x hx
    rcases mem_insert.mp hx with he | he
    · exact he.symm ▸ ha
    rcases mem_insert.mp he with he'|he'
    · exact he'.symm ▸ hb
    exact (mem_singleton.mp he').symm ▸ hd'
  have count : ({a,b,d} : Finset ℕ).card = 3 := by
    have ab : a ≠ b := by omega
    have ad : a ≠ d := by omega
    have bd : b ≠ d := by omega
    simp [ab,ad,bd]
  by_cases small : 3*N ≤ 13*(3*y+1)
  · exact Or.inl ⟨small,count.symm.trans_le (card_le_card sub)⟩
  obtain ⟨v,⟨hv,ov⟩,vl,vu,vg⟩ := fourth_trace hy h₅
  have hv' : v ∈ family N y :=
    spare h hc ov hv (by decide) vg (by omega) (by omega) (by omega)
  have other : v ∉ ({a,b,d} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  exact Or.inr (by
    have hs := card_le_card (insert_subset hv' sub)
    rw [card_insert_of_notMem other,count] at hs
    exact hs)

theorem open_or_gap (h : Active c y) (hn : 4*y+1 < N) :
    0 < (family N (4*y+1)).card ∨
    (y%3=2 ∧ 12*y+3 ≤ N ∧ N ≤ 16*y+5) := by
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
  exact Or.inr ⟨hm,by omega,by omega⟩

#print axioms crowded
#print axioms open_or_gap
end CollatzLocal.Narrow.RangePlus.Close
end
