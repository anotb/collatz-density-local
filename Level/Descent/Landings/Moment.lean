module

public import Level.Descent.Landings.Meeting

/-!
# What a finite sample of trajectory minima can rule out

For each odd start in (N/3,N), follow the ordinary orbit for T steps
and add its smallest value so far. Every distinct odd unit that is its
own global minimum contributes a fixed amount to this sample once N is
large enough. The lower bound holds at every observation time T.
-/

@[expose] public section
namespace CollatzLocal.Ceiling
open Finset Gate Passage

variable {N T b c y D : ℕ}

/-- The smallest of the first T+1 values, including the start. -/
def observed (y T : ℕ) : ℕ :=
  ((range (T + 1)).image (fun i => collatz^[i] y)).min'
    ⟨y,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩

def totalMin (N T : ℕ) : ℕ := ∑ y ∈ band N, observed y T

theorem observed_le {i : ℕ} (hi : i ≤ T) (y : ℕ) :
    observed y T ≤ collatz^[i] y :=
  min'_le _ _ (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)

private theorem arrived_at (h : y ∈ arrivals b N) :
    y ∈ band N ∧ (∀ j : ℕ, b ≤ collatz^[j] y) ∧ ∃ i : ℕ, collatz^[i] y = b := by
  classical
  obtain ⟨hN,h3,ho,hs,⟨i,_,hi⟩,_⟩ := mem_filter.mp h
  exact ⟨mem_band.mpr ⟨h3,mem_range.mp hN,ho⟩, hs, i, hi⟩

private theorem one_mark (S : Finset ℕ) (y N T : ℕ) :
    (∑ b ∈ S, if y ∈ arrivals b N then b else 0) ≤ observed y T := by
  classical
  by_cases h : ∃ b ∈ S, y ∈ arrivals b N
  · obtain ⟨b,hb,hy⟩ := h
    rw [sum_eq_single_of_mem b hb, ite_eq_left hy]
    · obtain ⟨i,_,hi⟩ := mem_image.mp (min'_mem ((range (T+1)).image fun j => collatz^[j] y)
        ⟨y,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩)
      exact ((arrived_at hy).2.1 i).trans_eq hi
    · intro c _ hne
      apply ite_eq_right
      intro hc
      obtain ⟨_,hb',i,hi⟩ := arrived_at hy
      obtain ⟨_,hc',j,hj⟩ := arrived_at hc
      exact hne (le_antisymm ((hc' i).trans_eq hi) ((hb' j).trans_eq hj))
  · have hzero (b : ℕ) (hb : b ∈ S) : (if y ∈ arrivals b N then b else 0) = 0 :=
      ite_eq_right fun hy => h ⟨b,hb,hy⟩
    rw [sum_eq_zero hzero]
    exact Nat.zero_le _

/-- The comparison uses only a finite sum of finite trajectory minima. -/
theorem count_minima (S : Finset ℕ) (hs : ∀ b ∈ S, Bottom b ∧ b ≤ D)
    (hn : 2 ^ (4269617743 : ℕ) * D ≤ N) (T : ℕ) :
    N * S.card ≤ 2 ^ (3746232315 : ℕ) * totalMin N T := by
  classical
  let K : ℕ := 2 ^ (3746232315 : ℕ)
  calc
    N * S.card = ∑ _b ∈ S, N := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ b ∈ S, K * (∑ y ∈ band N, if y ∈ arrivals b N then b else 0) := by
      apply sum_le_sum
      intro b hb
      have sub : arrivals b N ⊆ band N := fun _ h => (arrived_at h).1
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub,
        sum_const, smul_eq_mul, Nat.mul_comm (arrivals b N).card, ← Nat.mul_assoc]
      exact arrival_count (hs b hb).1 ((Nat.mul_le_mul_left _ (hs b hb).2).trans hn)
    _ ≤ K * totalMin N T := by
      rw [← mul_sum, sum_comm]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun y _ => one_mark S y N T)

end CollatzLocal.Ceiling
end
