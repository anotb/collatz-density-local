module

public import Level.Descent.Landings.Runs

/-!
# A fixed ceiling from bounded averages along a subsequence

At each sample size one can choose the length of the finite observation
afresh. Only the sum over odd starts in the upper two thirds is used.
-/

@[expose] public section
namespace CollatzLocal.Ceiling
open Finset Passage Gate

/-- A single positive integer bounds a visit of every positive orbit. -/
def FixedBound : Prop := ∃ B : ℕ, ∀ x : ℕ, 0 < x → Lands B x

/-- The lengths T may depend on the sample sizes N. -/
def BoundedMeans : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, ∃ N T : ℕ, L ≤ N ∧ totalMin N T ≤ C * N

private theorem unbounded_marks (h : ¬ FixedBound) (k : ℕ) :
    ∃ D : ℕ, ∃ S : Finset ℕ, S.card = k ∧ ∀ b ∈ S, Bottom b ∧ b ≤ D := by
  induction k with
  | zero => exact ⟨0, ∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨D,S,hc,hS⟩ := ih
    have hn : ¬∀ x : ℕ, 0 < x → Lands (D+1) x := fun hg => h ⟨D+1,hg⟩
    push Not at hn
    obtain ⟨x,hx,hm⟩ := hn
    obtain ⟨b,_,hb,i,hi⟩ := orbit_point hx
    have hD : D < b := by
      by_contra! he
      exact hm ⟨i,hi.trans_lt (Nat.lt_succ_of_le he)⟩
    have hout : b ∉ S := fun hs => hD.not_ge (hS b hs).2
    refine ⟨b,insert b S,by rw [card_insert_of_notMem hout, hc],?_⟩
    intro c hcs
    rcases mem_insert.mp hcs with rfl | hs
    · exact ⟨hb,le_rfl⟩
    · exact ⟨(hS c hs).1,(hS c hs).2.trans hD.le⟩

theorem fixed_of_average (h : BoundedMeans) : FixedBound := by
  obtain ⟨C,hC⟩ := h
  by_contra he
  let K : ℕ := 2 ^ (3746232315 : ℕ)
  obtain ⟨D,S,hc,hS⟩ := unbounded_marks he (K*C+1)
  obtain ⟨N,T,hN,hT⟩ := hC (2 ^ (4269617743 : ℕ) * D + 1)
  have hpos : 0 < N := (Nat.succ_pos _).trans_le hN
  have hl := (count_minima S hS (Nat.le_of_succ_le hN) T).trans (Nat.mul_le_mul_left K hT)
  rw [hc,Nat.mul_comm N, ← Nat.mul_assoc K] at hl
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (K*C)) hpos).not_ge hl

theorem average_of_fixed (h : FixedBound) : BoundedMeans := by
  classical
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun N => ?_⟩
  have hw (x : ℕ) (hx : x ∈ band N) : ∃ i : ℕ, collatz^[i] x < B :=
    hB x (mem_band.mp hx).2.2.pos
  choose! f hf using hw
  let T := (band N).sup f
  refine ⟨N,T,le_rfl,?_⟩
  have sub : band N ⊆ range N := fun _ h => mem_range.mpr (mem_band.mp h).2.1
  calc
    totalMin N T ≤ ∑ _x ∈ band N, B :=
      sum_le_sum fun x hx => (observed_le (le_sup (f := f) hx) x).trans (hf x hx).le
    _ ≤ B * N := by
      rw [sum_const,smul_eq_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ ((card_le_card sub).trans_eq (card_range _))

theorem fixed_iff_average : FixedBound ↔ BoundedMeans :=
  ⟨average_of_fixed,fixed_of_average⟩

end CollatzLocal.Ceiling
end
