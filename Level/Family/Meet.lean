module

public import Level.Family.Many
public import Level.Five.LiftDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stopping the sweeps before the failure set is empty

We retain all successful vertices of a single layer in the tree of 5.
Their inverse columns will be counted separately.
-/

@[expose] public section
namespace FourRoute.Ten.Tree
open Finset Real
open Route (P fiber loss)

private theorem fiber_bound {n c : ℕ} {d : ℝ} (hd : 1.1 * (n : ℝ) + 128 ≤ 4 * d)
    (h : 0 < c → d ≤ loss n c) :
    2 ^ 32 * (c : ℝ) ≤ root (3 ^ n) ^ 3 := by
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have hr := root_pos (by positivity : 0 < (3 : ℕ) ^ n)
  by_cases hc : c = 0
  · rw [hc, Nat.cast_zero, mul_zero]
    positivity
  have hc' : 0 < (c : ℝ) := by positivity
  have he := h (Nat.pos_of_ne_zero hc)
  rw [loss, log_div hp.ne' hc'.ne'] at he
  have hle : log (P n : ℝ) ≤ log ((3 ^ n : ℕ) : ℝ) :=
    log_le_log hp (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by omega)))
  have hh : 4 * log (root (3 ^ n)) = log ((3 ^ n : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat, root_pow] using (log_pow (root (3 ^ n)) 4).symm
  have h3 : log ((3 ^ n : ℕ) : ℝ) ≤ 1.1 * n := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [log_three_lt_d9]) (Nat.cast_nonneg _)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) hc'.ne', log_pow, log_pow]
  push_cast
  linarith only [hd, he, hle, hh, h3, log_two_lt_d9]

variable {n j : ℕ}

theorem split_layer (hn : 1 ≤ n)
    {L : Finset ℕ} (hl : L ⊆ layer (3 ^ n) j)
    {p : ℤ → Prop} (h : ∀ u ∈ L, p u) :
    L.card ≤ (fiber n p 1).card + (fiber n p 2).card := by
  classical
  let row (y : ℕ) := (fiber n p y).image (fun z => y + 3 * z.val)
  have hsub : L ⊆ row 1 ∪ row 2 := by
    intro u hu
    have hm := mem_layer.mp (hl hu)
    have hh : u < 3 * P n := by
      rw [P, ← pow_succ', Nat.sub_add_cancel hn]
      exact hm.1
    have h3 := hm.2.2.1
    let z : ZMod (P n) := (u / 3 : ℕ)
    have hz : z.val = u / 3 := ZMod.val_natCast_of_lt (by omega)
    have hin (y : ℕ) (hy : u = y + 3 * z.val) : u ∈ row y := by
      refine mem_image.mpr ⟨z, ?_, hy.symm⟩
      rw [fiber, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have he : (u : ℤ) = y + 3 * (z.val : ℤ) := by exact_mod_cast hy
      rw [← he]
      exact h _ hu
    rw [mem_union]
    rcases (show u % 3 = 1 ∨ u % 3 = 2 by omega) with hu | hu
    · exact Or.inl (hin 1 (by omega))
    · exact Or.inr (hin 2 (by omega))
  have h1 : (row 1).card ≤ (fiber n p 1).card := by
    simpa only [row, Nat.cast_one] using
      (card_image_le (s := fiber n p ((1 : ℕ) : ℤ)) (f := fun z => 1 + 3 * z.val))
  have h2 : (row 2).card ≤ (fiber n p 2).card := by
    simpa only [row, Nat.cast_ofNat] using
      (card_image_le (s := fiber n p ((2 : ℕ) : ℤ)) (f := fun z => 2 + 3 * z.val))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))

theorem intersect {q e : ℕ} {G : ℕ → Prop} {d : ℝ} (hn : 40 ≤ n)
    (hd : 1.1 * (n : ℝ) + 128 ≤ 4 * d) (h : BadReal q G n e d) :
    ∃ j < 64 * n, ∃ U : Finset ℕ, U ⊆ layer (3 ^ n) j ∧
      root (3 ^ n) ^ 3 < 2 ^ 31 * (U.card : ℝ) ∧ ∀ u ∈ U, Can q G n e u := by
  classical
  obtain ⟨j, hj, hlarge⟩ := many hn
  let L := layer (3 ^ n) j
  let F := L.filter fun u : ℕ => Can q G n e u
  let B := L.filter fun u : ℕ => ¬ Can q G n e u
  refine ⟨j, hj, F, filter_subset _ _, ?_, fun _ hu => (mem_filter.mp hu).2⟩
  let p : ℤ → Prop := fun x => ¬ Can q G n e x
  have hs := split_layer (n := n) (j := j) (p := p) (L := B) (by omega)
    (filter_subset _ _) (fun _ hu => (mem_filter.mp hu).2)
  have hs' : (B.card : ℝ) ≤ ((fiber n p 1).card : ℝ) + (fiber n p 2).card := by
    exact_mod_cast hs
  have hb (y : ℤ) (hy : ¬(3:ℤ) ∣ y) :
      2 ^ 32 * ((fiber n p y).card : ℝ) ≤ root (3 ^ n) ^ 3 :=
    fiber_bound hd fun hpos => h.2 y hy (card_pos.mp hpos)
  have hh : (F.card : ℝ) + B.card = L.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := L) (fun u : ℕ => Can q G n e u)
  change root (3 ^ n) ^ 3 < 2 ^ 30 * (L.card : ℝ) at hlarge
  linarith only [hs', hlarge, hh, hb 1 (by decide), hb 2 (by decide)]

/-- A rational comparison suffices for the number of binary digits saved. -/
theorem save {k : ℕ}
    (h : 4 * ((k : ℝ) + 31) * log 2 ≤ 3 * (n : ℝ) * log 3)
    {U : Finset ℕ} (hu : root (3 ^ n) ^ 3 < 2 ^ 31 * (U.card : ℝ)) :
    2 ^ k ≤ U.card := by
  have hr := root_pos (by positivity : 0 < (3 : ℕ) ^ n)
  have hh : 4 * log (root (3 ^ n)) = log ((3 ^ n : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat, root_pow] using (log_pow (root (3 ^ n)) 4).symm
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hh
  have hl : (2 : ℝ)^31 * 2^k ≤ root (3 ^ n)^3 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
    push_cast
    linarith only [h,hh]
  have hout := lt_of_le_of_lt hl hu
  have hl' := (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2^31)).mp hout
  exact_mod_cast hl'.le

end FourRoute.Ten.Tree
end
