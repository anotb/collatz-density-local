module

public import Level.Count.Comparison.ErrorPrice
public import Level.Count.Comparison.ErrorPrefix
public import Level.Count.Comparison.ErrorEntry
public import Level.Count.Comparison.ActiveFamily

/-!
# Removing the next clock window

Keep the first two windows in the old continuation exactly when the
schedule requires them. In the comparisons at 28 and 29 no new endpoint
is imposed. The first two entrance windows are charged separately.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

variable {j n : ℕ}

private theorem later_edge {i : ℕ} (hji : j ≤ i) (hi : i ≤ 256) : lateEdge j ≤ lateEdge i := by
  induction i, hji using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    have h := grid (j := i) hi
    exact (ih (by omega)).trans (Nat.add_le_add (Nat.mul_le_mul_left 2 h.lt.le) h.hi_le)

theorem window_fee (hj : j + n + 1 ≤ 256) :
    (∑ S ∈ window j, (bmass (tails j n S) - bmass (tails j (n + 1) S))) ≤
      endpointFee j (j + n + 1) := by
  have h₀ := d_le (Nat.le_add_right j n) (by omega)
  have h₁ := d_lt (j := j+n) (by omega)
  have hh : 0 < d (j + n + 1) - d j := by omega
  have hab : earlyEdge j ≤ lateEdge j := by unfold earlyEdge lateEdge; omega
  have hb := later_edge (j := j) (by omega : j ≤ j + n + 1) hj
  refine le_trans ?_ (window_excess hh hab hb (earlyEdge (j + n + 1)))
  refine sum_le_sum fun S hS => ?_
  have hs : S ≤ lateEdge (j + n + 1) := (mem_window.mp hS).2.trans hb
  refine endpoint_loss hh hs (tails_prefix (by omega) _) (tails_prefix (by omega) _) ?_ ?_
  · intro u hu
    rw [tails_count (by omega) hu]
    omega
  · intro u hu v he ht hw
    refine mem_tails.mpr ⟨u, hu, v, mem_block.mpr ⟨?_, ht, ?_⟩, rfl⟩
    · rw [ones_append, tails_count (by omega) hu] at he
      omega
    · rw [List.length_append, ← Nat.add_assoc] at hw
      exact hw

theorem entrance_debit :
    0.376 * (∑ S ∈ window 0, (1 - bmass (tails 0 2 S))) ≤ 0.745 := by
  have h := add_le_add (window_fee (j := 0) (n := 0) (by decide))
    (window_fee (j := 0) (n := 1) (by decide))
  rw [← sum_add_distrib] at h
  have he (S : ℕ) : bmass (tails 0 0 S) = 1 := by simp [tails, bmass]
  simp only [he, sub_add_sub_cancel] at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 0.376)).trans ?_
  obtain ⟨hd₀, hd₁, hd₂, _, hl₀, hl₁, hl₂, hh₀, hh₁, hh₂⟩ := start_dates
  simp only [endpointFee, earlyEdge, lateEdge, hd₀, hd₁, hd₂, hl₀, hl₁, hl₂,
    hh₀, hh₁, hh₂, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  exact Endpoint.two_windows

theorem window_debit (hj : j < 256) :
    0.376 * (∑ S ∈ window j,
      (bmass (tails j (look j) S) - bmass (tails j (1 + look (j + 1)) S))) ≤ endpointCost j := by
  rw [endpointCost]
  split
  · rename_i he
    simp [he]
  · rename_i he
    have hn : 1 + look (j + 1) = look j + 1 := by unfold look at *; omega
    have hd : j + look j + 1 ≤ 256 := by unfold look; omega
    rw [hn]
    exact mul_le_mul_of_nonneg_left (window_fee hd) (by norm_num)

end CollatzLocal.Narrow
end
