module

public import PlusFine

/-!
# Landing in the open band from the previous sibling

Choose u = 4y+1 just below N. If N is still below 3u, the sibling
itself lands. Otherwise N ranges from 12y+3 to 16y+5. According to
y modulo three, an inverse letter at y, u, or 4u+1 lands directly
in this entire gap. The previous allowance of 8192 can be reduced to 16.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Close
open Rise FourRoute.Ten.Tree Finset Five Sprout Sprout.Square
open CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1000000

variable {c y N m n f : ℕ} {p : Prices m n}

private theorem gap (h : Active c y) (hc : 1 ≤ c)
    (hl : 12*y+3 ≤ N) (hu : N ≤ 16*y+5) : 0 < (family N y).card := by
  have hy := h.2.1
  rcases show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega with hm | hm | hm
  · have hz : (4*(4*y+1)+1)%3 = 2 := by omega
    have he := relation_two hz
    have a := h.rise.rise.two (by omega) hz
    refine card_pos.mpr ⟨child (4*(4*y+1)+1) 1,mem_family.mpr ⟨?_,1,2,?_⟩⟩
    · exact (a.paced (by omega)).mem_band (by omega) (by omega)
    exact Renew.step_two h.rise.rise.2.2.1 hz
  · have s : Letter (4*y+1) 3 ((32*y+7)/3) := ⟨by decide, by omega⟩
    refine card_pos.mpr ⟨(32*y+7)/3,mem_family.mpr ⟨?_,1,1,?_⟩⟩
    · exact ((h.rise.paced (by omega)).advance s).mem_band (by omega) (by omega)
    exact s.parent h.rise.2.2.1
  · have s : Letter y 5 ((32*y-1)/3) := ⟨by decide, by omega⟩
    refine card_pos.mpr ⟨(32*y-1)/3,mem_family.mpr ⟨?_,1,0,?_⟩⟩
    · exact ((h.paced hc).advance s).mem_band (by omega) (by omega)
    exact s.parent h.2.2.1

private theorem last (N k : ℕ) : ∀ c y : ℕ, N ≤ 4*y+1+k →
    Active c y → 1 ≤ c → 4*y+1 < N → 0 < (family N y).card := by
  induction k with
  | zero => intro c y h _ _ hl; omega
  | succ k ih =>
    intro c y hk h hc hn
    by_cases next : 16*y+5 < N
    · exact (ih _ _ (by omega) h.rise (by omega) (by omega)).trans_le (rise_count N y)
    by_cases low : N < 3*(4*y+1)
    · exact card_pos.mpr ⟨4*y+1,mem_family.mpr
        ⟨(h.rise.paced (by omega)).mem_band low hn,0,1,rfl⟩⟩
    exact gap h hc (by omega) (by omega)

theorem family_close (h : Active c y) (hc : 1 ≤ c) (hn : 4*y+1 < N) :
    0 < (family N y).card :=
  last N N c y (Nat.le_add_left ..) h hc hn

theorem root_ready (hn : 6 ≤ N) : 0 < (family N 5).card := by
  by_cases large : 4*5+1 < N
  · exact family_close start (by decide) large
  by_cases low : N < 15
  · exact card_pos.mpr ⟨5,mem_family.mpr ⟨paced_five.mem_band low (by omega),0,0,rfl⟩⟩
  have s : Letter 5 3 13 := ⟨by decide, by decide⟩
  exact card_pos.mpr ⟨13,mem_family.mpr ⟨(paced_five.advance s).mem_band (by omega) (by omega),
    1,0,s.parent (by decide)⟩⟩

theorem short_path (N : ℕ) :
    Walk (3*N) 16 (fun c y => Active c y ∧ 0 < (family N y).card)
      (fun z => 0 < (family N z).card) := by
  refine ⟨fun _ _ h => h.1, fun _ _ h _ => h.2, ?_, ?_, ?_⟩
  · intro c y h hn
    exact ⟨h.1.rise,family_close h.1.rise (by omega) (by omega)⟩
  · intro c y h hn hc hy
    have := relation_one hy
    exact ⟨h.1.one hc hy,family_close (h.1.one hc hy) hc (by omega)⟩
  · intro c y h hn hc hy
    have := relation_two hy
    exact ⟨h.1.two hc hy,
      (family_close (h.1.two hc hy).rise (by omega) (by omega)).trans_le (rise_count N _)⟩

def cost (m n f : ℕ) := 16^m*f^n*16^m

theorem unrounded (t : Certificate p f) (N : ℕ) (h : 6 ≤ N) :
    3^m*N^m ≤ cost m n f * (clockBand N).card^n := by
  obtain ⟨w,law⟩ := t
  obtain ⟨A,ha,hg⟩ := law.grow (short_path N) (by decide) law.bound
    (show Active 1 5 ∧ 0 < (family N 5).card from ⟨start,root_ready h⟩)
  have wt : 0 < w 1 5 := law.tip
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < w 1 5 ^ n)
  calc
    _ = (3*N)^m * w 1 5 ^ n := by rw [mul_pow]
    _ ≤ 16^m * (f * w 1 5)^n * 16^m * A.card^n := hg
    _ = cost m n f * A.card^n * w 1 5 ^ n := by unfold cost; rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (ha.apart.count ha.good) n))

#print axioms family_close
#print axioms root_ready
#print axioms short_path
#print axioms unrounded
end CollatzLocal.Narrow.RangePlus.Close
end
