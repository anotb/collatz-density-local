module

public import Level.Count.Base.GateBatchScore

/-! Recovery of the surviving population and an unrestricted count at a binary cut. -/

@[expose] public section
namespace CollatzLocal.Batch
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzPosDens.Level.FixedTime

def yes (t x : ℕ) := if Survives t x then 1 else 0
def firstCount (k : ℕ) := pack 27 43 base k % (base - 1)

variable {n t k : ℕ}

theorem power_flat (j : ℕ) : base ^ j ≡ 1 [MOD base - 1] := by
  simpa using (show base ≡ 1 [MOD base - 1] by decide).pow j

theorem flatten (n : ℕ) (f : ℕ → ℕ) : vec n f ≡ ∑ i ∈ range n, f i [MOD base - 1] := by
  induction n with
  | zero => simp [vec, Nat.ModEq]
  | succ n ih =>
    rw [vec_last, sum_range_succ]
    exact ih.add (by simpa only [one_mul] using (power_flat n).mul_right (f n))

theorem yes_count (n : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    ∑ i ∈ range n, yes t (f i) = #{i ∈ range n | Survives t (f i)} := by
  rw [card_eq_sum_ones, sum_filter]
  rfl

theorem count_bits (hn : n < base - 1) (f : ℕ → ℕ) (t : ℕ) :
    countBits (vec n (fun i => life t (f i))) = ∑ i ∈ range n, yes t (f i) := by
  have he : vec n (fun i => life t (f i)) = high * vec n (fun i => yes t (f i)) := by
    rw [vec_mul]
    refine vec_congr fun i _ => ?_
    unfold life yes
    split <;> simp
  have hu : ∑ i ∈ range n, yes t (f i) < base - 1 := by
    rw [yes_count]
    exact ((card_filter_le _ _).trans_eq (card_range n)).trans_lt hn
  rw [countBits, he, Nat.mul_div_cancel_left _ (by decide : 0 < high)]
  exact (show _ = _ from flatten n (fun i => yes t (f i))).trans (Nat.mod_eq_of_lt hu)

theorem population (hk : 2 ^ k < base - 1) :
    firstCount k = #{x ∈ range (2 ^ k) | Survives k x} := by
  have hv : (ballot 27 43 k).card < base - 1 :=
    ((card_filter_le _ _).trans_eq (card_range _)).trans_lt hk
  have ha (A : Finset ℕ) :
      ∑ x ∈ A, base ^ oddCount x k ≡ A.card [MOD base - 1] := by
    induction A using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert a A haa ih =>
      rw [sum_insert haa, card_insert_of_notMem haa, Nat.add_comm A.card]
      exact (power_flat _).add ih
  rw [firstCount, pack_eq (by decide) (by omega)]
  exact (show _ = _ from ha (ballot 27 43 k)).trans (Nat.mod_eq_of_lt hv)

end CollatzLocal.Batch
end
