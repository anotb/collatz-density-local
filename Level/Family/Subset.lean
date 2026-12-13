module

public import Level.Five.MarkerEstimate
public import Level.Five.LateMomentTransfer
public import Level.Family.Mean

/-!
# Complete-block estimates over an arbitrary subset of parents

Each error below is absolute. The reference mass in the main term
retains the restriction on parents. This makes it possible to
subtract a constant from the marker after the comparison.
-/

@[expose] public section
namespace CollatzLocal.Gate.Smooth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open CollatzLocal.Five LateMoment LatePair LateSchedule LatePrices

variable {t i j q L N : ℕ} {V W : Finset BWord} {F : ℕ → ℝ}

noncomputable def total (t : ℕ) (W V : Finset BWord) (F : ℕ → ℝ) : ℝ :=
  ∑ u ∈ W, ∑ v ∈ V, rawTerm t (u ++ v) * F (ones v)

private theorem total_proj (t : ℕ) (W : Finset BWord) (hV : V ⊆ allWords L)
    (hq : ∀ v ∈ V, ones v ≤ q) (hn : q ≤ N) (hF : ∀ d, 0 ≤ F d) :
    total t W V F ≤ weigh t W (proj q (markedBits N L F)) := by
  have he : total t W V F = weigh t W (markedMass N V F) := by
    unfold total weigh Five.markedMass
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [mul_left_comm (rawTerm t u), singleton_mass ((hq _ hv).trans hn), mul_comm]
  rw [he, ← markedMass_proj hq F N]
  exact weigh_mono (proj_mono q (markedMass_upper hV hF))

private theorem subset_reference (ht : 1 ≤ t) (hW : W ⊆ parents j)
    (hj : Middle i) (hij : kM i ≤ kM j) :
    weigh t W (proj (kM i) (bits (lateLength j) (lateLength j))) ≤
      (∑ u ∈ W, one t j u) + D j (masses t j) (kM i) := by
  have h := (abs_le.mp (reference ht hW (marked_floor hj)
    (hij.trans (min_M j)) (B_le j))).2
  have hhi := (high_le_block j).trans (B_le j)
  have hw : weigh t W (groupMass (lateLength j) (block j)) = (∑ u ∈ W, one t j u) := by
    exact one_weigh t j W hhi
  rw [hw] at h
  exact (sub_le_iff_le_add'.mp h)

private theorem marker_high_cost (hM : Comparison (masses t)) (hj : Middle j) :
    Real.sqrt (K j * masses t j) * (7 * g j (kM j)) + K j * (7 * h (kM j)) ≤
      0.0015 * masses t 1 := by
  have p := table_M hM.base hj.1
  linarith only [p.pair_first hM.base (hM.mass_le j), p.pair_second hM.base, hM.base]

theorem marker_low_error (hM : Comparison (masses t)) (hj : Middle j) :
    K j * (7 / 2 ^ 80) ≤ 0.000003 * masses t 1 := by
  unfold K
  linarith only [scale_linear j, hj.2, hM.base]

theorem ledger (ht : 1 ≤ t) (hw : W ⊆ parents j) {p : ℝ} (hprice : 0 ≤ p)
    (hj : Middle i) (hij : kM i ≤ kM j)
    (hV : V ⊆ allWords L)
    (hcnt : ∀ w ∈ V, ones w ≤ q)
    (hfit : 1585 * q ≤ 1000 * L) (hl : L ≤ lateLength j)
    (hk : kM i ≤ q) (hq : (q : ℝ) ≤ 0.1275 * lateLength j)
    (hhead : lowHead i ≤ L) (hF : ∀ d, 0 ≤ F d ∧ F d ≤ 7)
    (hm : ∀ d : ℕ, |(d : ℝ) - (lowHead i : ℝ) / 2| ≤ Real.sqrt (lateLength i) / 32 →
      (∑ v ∈ allWords (L - lowHead i), F (d + ones v)) ≤
        (2 : ℝ) ^ (L - lowHead i) * p) :
    total t W V F ≤
      p * ((∑ u ∈ W, one t j u) + D j (masses t j) (kM i)) +
      K j * (7 / 2 ^ 80) +
      (√(K j * masses t j) * (7 * g j (kM i)) + K j * (7 * h (kM i))) := by
  have hqN : q ≤ lateLength j := by omega
  obtain ⟨R, hR, hR', he⟩ := hj.marked_low hhead hl hF hprice hm
  have he' := weigh_projection_upper hR he (hk.trans hqN) ht hw ((Nat.cast_le.mpr hk).trans hq)
  have hlow := he'.trans (add_le_add
    (mul_le_mul_of_nonneg_left (subset_reference ht hw hj hij) hprice)
    (mul_le_mul_of_nonneg_left hR' (K_pos j).le))
  have hprec : 10000 * q ≤ 1275 * lateLength j := by
    have : 10000 * (q : ℝ) ≤ 1275 * lateLength j := by linarith only [hq]
    exact_mod_cast this
  have hband := markedBits_bandBound (marked_floor hj) hk hprec hqN hl hfit hF
  have hhi := bound_test ht hw hq hk hqN hband
    (mul_nonneg (by norm_num) (g_nonneg _ _))
  unfold detail at hhi
  rw [weigh_sub] at hhi
  refine (total_proj t W hV hcnt hqN (fun d => (hF d).1)).trans ?_
  exact (sub_le_iff_le_add'.mp (abs_le.mp hhi).2).trans (add_le_add hlow le_rfl)

structure Window (j L q : ℕ) (V : Finset BWord) : Prop where
  subset : V ⊆ allWords L
  counts : ∀ w ∈ V, ones w ≤ q
  fit : 1585 * q ≤ 1000 * L
  width : L ≤ lateLength j
  floor : kM j ≤ q
  precision : (q : ℝ) ≤ 0.1275 * lateLength j
  head : lowHead j ≤ L
  small : (L : ℝ) ≤ 0.255 * lateLength j

theorem first_window (hj : Middle j) : Window j (B j) (hi j) (block j) := by
  refine ⟨first_subset j, first_count j, first_size j, B_le j, (min_M j).trans (min_first j),
    hi_max j, hj.lowHead_block, ?_⟩
  linarith only [(block_bounds j).2, length_pos j]

theorem double_window (hj : Middle j) : Window j (jointLength j) (Q j) (both j) := by
  refine ⟨both_subset j, both_count j, joint_size j, joint_le j, (min_M j).trans (min_two j),
    joint_high j, hj.lowHead_joint, ?_⟩
  rw [jointLength, Nat.cast_add]
  linarith only [joint_length j, length_pos j]

theorem price (ht : 1 ≤ t) (hM : Comparison (masses t)) (hw : W ⊆ parents j)
    (hj : Middle j) (h : Window j L q V) {p : ℝ} (hp : 0 ≤ p)
    (hF : ∀ d, 0 ≤ F d ∧ F d ≤ 7)
    (hm : ∀ d : ℕ, |(d : ℝ) - (lowHead j : ℝ) / 2| ≤ Real.sqrt (lateLength j) / 32 →
      (∑ v ∈ allWords (L - lowHead j), F (d + ones v)) ≤
        (2 : ℝ) ^ (L - lowHead j) * p) :
    total t W V F ≤ p * ((∑ u ∈ W, one t j u) + 0.000211 * masses t 1) +
      0.001503 * masses t 1 := by
  refine (ledger ht hw hp hj le_rfl h.subset h.counts h.fit h.width h.floor h.precision
    h.head hF hm).trans ?_
  have hd := D_M hM.base (hM.mass_le j) hj.1
  linarith only [mul_le_mul_of_nonneg_left hd.le hp, marker_high_cost hM hj, marker_low_error hM hj]

theorem one_upper (hM : Comparison (masses t)) (hw : W ⊆ parents j) :
    ∑ u ∈ W, one t j u ≤ 1.001 * masses t 1 := by
  refine (sum_le_sum_of_subset_of_nonneg hw (fun u _ _ => one_nonneg _ _ _)).trans ?_
  rw [sum_one]
  exact (hM.stable_next j).2

end CollatzLocal.Gate.Smooth
end
