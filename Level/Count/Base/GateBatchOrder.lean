module

public import Level.Count.Base.GateBatchScan

/-! A test for strict increasing order, including the upper end of the packet. -/

@[expose] public section
namespace CollatzLocal.Batch
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzPosDens.Level.FixedTime

def nextAt (n c : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i + 1 < n then f (i + 1) else c

variable {n a c X : ℕ} {f g : ℕ → ℕ}

theorem next_vec (hn : 0 < n) (hf : Fits n f) (c : ℕ) :
    follows n c (vec n f) = vec n (nextAt n c f) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [follows, vec_step, Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt (hf 0 hn),
      zero_add, Nat.add_sub_cancel, bound_pow, vec_last, nextAt, ite_eq_right (by omega),
      mul_comm c]
    congr 1
    exact vec_congr fun i hi => (ite_eq_left (by omega : i + 1 < n + 1)).symm

theorem ordered_pairs (hf : Clean n f) (hg : Clean n g)
    (h : (vec n g + mask n - (vec n f + repeatOnes n)) &&& mask n = mask n) :
    ∀ i < n, f i < g i := by
  have hlo (i : ℕ) (hi : i < n) : f i + 1 ≤ g i + high := by
    have := hf i hi
    omega
  have hhi : Fits n (fun i => g i + high - (f i + 1)) := by
    intro i hi
    have := hg i hi
    change g i + high - (f i + 1) < base
    rw [twice]
    omega
  rw [mask_eq, ones, vec_sum, vec_sum, vec_diff hlo, vec_mask hhi (const_fits (by decide))] at h
  have hz := vec_inj (fun _ _ => (Nat.and_le_right ..).trans_lt (by decide : high < base))
    (const_fits (by decide : high < base)) h
  intro i hi
  have hv := hz i hi
  rw [top_bit (hhi i hi)] at hv
  change (if high ≤ g i + high - (f i + 1) then high else 0) = high at hv
  have hp : 0 < high := by decide
  split at hv <;> omega

theorem ordered_data (hn : 0 < n) (hc : c < high) (ho : ordered n a c X) :
    StrictMonoOn (digit X) (range n) ∧ ∀ i < n, digit X i ∈ Ico a c := by
  obtain ⟨hu, hl, hm, hs⟩ := ho
  rw [bound_pow] at hu
  have he := vec_digit hu
  rw [← he] at hm hs
  have ha := clean_of (digit_lt X n) hm
  rw [next_vec hn (digit_lt X n)] at hs
  have hb : Clean n (nextAt n c (digit X)) := by
    intro i _
    unfold nextAt
    split
    · exact ha _ (by assumption)
    · exact hc
  have ht := ordered_pairs ha hb hs
  have hs' (j : ℕ) (hj : j < n) (i : ℕ) (hi : i < j) : digit X i < digit X j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hw := ht j (by omega)
      rw [nextAt, ite_eq_left hj] at hw
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
      · exact hw
      · exact (ih (by omega) lt).trans hw
  refine ⟨fun i _ j hj hij => hs' _ (mem_range.mp hj) _ hij, ?_⟩
  intro i hi
  have hlo : a ≤ digit X 0 := by simpa [digit] using hl
  have hhi := ht (n - 1) (by omega)
  rw [nextAt, ite_eq_right (by omega)] at hhi
  refine mem_Ico.mpr ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl|hp
    · exact hlo
    · exact hlo.trans (hs' i hi 0 hp).le
  · rcases Nat.eq_or_lt_of_le (show i ≤ n - 1 by omega) with heq|lt
    · rwa [heq]
    · exact (hs' _ (by omega) _ lt).trans hhi

end CollatzLocal.Batch
end
