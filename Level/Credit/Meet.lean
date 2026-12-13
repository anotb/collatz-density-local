module

public import Level.Credit.Many
public import Level.Family.Meet
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Intersecting a large inverse layer with the reachable residues

Each exceptional fiber is small compared to the layer. At least
half the lower bound on the number of vertices survives both fibers.
-/

@[expose] public section
namespace FourRoute.Ten.Credit
open Finset Real
open Route (P fiber loss)
open FourRoute.Ten.Tree (layer)

private theorem fiber_bound {n c : ℕ} {d w a : ℝ} (hw : 0 < w) (ha : 0 < a)
    (hd : (n : ℝ) * log 3 + log (4 * a) ≤ d + log w)
    (h : 0 < c → d ≤ loss n c) :
    4 * a * (c : ℝ) ≤ w := by
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  by_cases hc : c = 0
  · rw [hc, Nat.cast_zero, mul_zero]
    exact hw.le
  have hc' : 0 < (c : ℝ) := by positivity
  have he := h (Nat.pos_of_ne_zero hc)
  rw [loss, log_div hp.ne' hc'.ne'] at he
  have hle : log (P n : ℝ) ≤ log ((3 ^ n : ℕ) : ℝ) :=
    log_le_log hp (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hle
  apply (log_le_log_iff (by positivity) hw).mp
  rw [log_mul (by positivity) hc'.ne']
  linarith only [hd, he, hle]

private theorem collect {n q e j : ℕ} {G : ℕ → Prop} {d w a : ℝ} (hn : 1 ≤ n)
    (h : BadReal q G n e d) (hlarge : w < a * ((layer (3 ^ n) j).card : ℝ))
    (hw : 0 < w) (ha : 0 < a) (hd : (n : ℝ) * log 3 + log (4 * a) ≤ d + log w) :
    ∃ U : Finset ℕ, U ⊆ layer (3 ^ n) j ∧ log w - log (2 * a) ≤ log U.card ∧
      U.Nonempty ∧ ∀ u ∈ U, Can q G n e u := by
  classical
  let L := layer (3 ^ n) j
  let F := L.filter fun u : ℕ => Can q G n e u
  let B := L.filter fun u : ℕ => ¬ Can q G n e u
  let p : ℤ → Prop := fun x => ¬ Can q G n e x
  have hs := Tree.split_layer (n := n) (j := j) (p := p) (L := B) hn
    (filter_subset _ _) (fun _ hu => (mem_filter.mp hu).2)
  have hs' : (B.card : ℝ) ≤ ((fiber n p 1).card : ℝ) + (fiber n p 2).card := by
    exact_mod_cast hs
  have hb (y : ℤ) (hy : ¬(3:ℤ) ∣ y) : 4 * a * ((fiber n p y).card : ℝ) ≤ w :=
    fiber_bound hw ha hd fun hpos => h.2 y hy (card_pos.mp hpos)
  have hh : (F.card : ℝ) + B.card = L.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := L) (fun u : ℕ => Can q G n e u)
  change w < a * (L.card : ℝ) at hlarge
  have hf : w < 2 * a * (F.card : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hs' ha.le, hlarge, congrArg (a * ·) hh,
      hb 1 (by decide), hb 2 (by decide)]
  have hp : 0 < (F.card : ℝ) :=
    pos_of_mul_pos_right (hw.trans hf) (by positivity)
  refine ⟨F, filter_subset _ _, ?_, card_pos.mp (Nat.cast_pos.mp hp),
    fun _ hu => (mem_filter.mp hu).2⟩
  have hl := log_le_log hw hf.le
  rw [log_mul (by positivity) hp.ne'] at hl
  linarith only [hl]

theorem intersect {n q e : ℕ} {G : ℕ → Prop} {d : ℝ} (hn : 10000 ≤ n)
    (hd : (1 - 5 / 6) * (n : ℝ) * log 3 + 23 ≤ d) (h : BadReal q G n e d) :
    ∃ j < 32 * n, ∃ U : Finset ℕ, U ⊆ layer (3 ^ n) j ∧
      5 / 6 * (n : ℝ) * log 3 - 22 ≤ log U.card ∧ U.Nonempty ∧
      ∀ u ∈ U, Can q G n e u := by
  obtain ⟨j, hj, hlarge⟩ := many hn
  have hp := root_pos (by positivity : 0 < (3 : ℕ) ^ n)
  have ht : (n : ℝ) * log 3 + log (4 * 2 ^ 30) ≤ d + log (root (3 ^ n) ^ 5) := by
    rw [show (4 : ℝ) * 2 ^ 30 = 2 ^ 32 by norm_num, log_pow, log_pow]
    push_cast
    linarith only [hd, log_root n, log_two_lt_d9]
  obtain ⟨U,hU,hl,hne,hh⟩ := collect (by omega) h hlarge (by positivity) (by positivity) ht
  refine ⟨j, hj, U, hU, ?_, hne, hh⟩
  rw [show (2 : ℝ) * 2 ^ 30 = 2 ^ 31 by norm_num, log_pow, log_pow] at hl
  push_cast at hl
  linarith only [hl, log_root n, log_two_lt_d9]

theorem intersect_gain {n q e : ℕ} {G : ℕ → Prop} {d : ℝ} (hn : 10000 ≤ n)
    (hd : (1 - 209 / 250) * (n : ℝ) * log 3 + 18 ≤ d) (h : BadReal q G n e d) :
    ∃ j < 32 * n, ∃ U : Finset ℕ, U ⊆ layer (3 ^ n) j ∧
      209 / 250 * (n : ℝ) * log 3 - 17 ≤ log U.card ∧ U.Nonempty ∧
      ∀ u ∈ U, Can q G n e u := by
  obtain ⟨j, hj, hlarge⟩ := amplified hn
  have hp := root_pos (by positivity : 0 < (3 : ℕ) ^ n)
  have ht : (n : ℝ) * log 3 + log (4 * 2 ^ 23) ≤
      d + log (root (3 ^ n) ^ 5 * 1.0058 ^ (51*n/100)) := by
    rw [show (4 : ℝ) * 2 ^ 23 = 2 ^ 25 by norm_num, log_pow]
    push_cast
    linarith only [hd, log_gain hn, log_two_lt_d9]
  obtain ⟨U,hU,hl,hne,hh⟩ := collect (by omega) h hlarge (by positivity) (by positivity) ht
  refine ⟨j, hj, U, hU, ?_, hne, hh⟩
  rw [show (2 : ℝ) * 2 ^ 23 = 2 ^ 24 by norm_num, log_pow] at hl
  push_cast at hl
  linarith only [hl, log_gain hn, log_two_lt_d9]

private theorem save_of_log {k : ℕ} {U : Finset ℕ}
    (h : (k : ℝ) * log 2 ≤ log U.card) (hne : U.Nonempty) : 2 ^ k ≤ U.card := by
  have hp : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hh : (2 : ℝ) ^ k ≤ U.card := by
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_pow]
    exact h
  exact_mod_cast hh

theorem save {n k : ℕ} {U : Finset ℕ}
    (h : (k : ℝ) * log 2 ≤ 5 / 6 * (n : ℝ) * log 3 - 22)
    (hu : 5 / 6 * (n : ℝ) * log 3 - 22 ≤ log U.card) (hne : U.Nonempty) :
    2 ^ k ≤ U.card := save_of_log (h.trans hu) hne

theorem save_gain {n k : ℕ} {U : Finset ℕ}
    (h : (k : ℝ) * log 2 ≤ 209 / 250 * (n : ℝ) * log 3 - 17)
    (hu : 209 / 250 * (n : ℝ) * log 3 - 17 ≤ log U.card) (hne : U.Nonempty) :
    2 ^ k ≤ U.card := save_of_log (h.trans hu) hne

end FourRoute.Ten.Credit
end
