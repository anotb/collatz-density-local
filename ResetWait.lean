module

public import Level.Five.GateNarrowForecastClockLaw
public import Level.Five.CrestCountCentral
import Level.Five.KrawPhaseWord
import Level.Dyadic.Bin

/-!
# A uniform modulus for a translated waiting-time window

The negative-binomial atom at time n + 1 is choose(n,k) / 2^(n+1)
when k + 1 ones are required. It is largest at n = 2k. Translating
an interval by one can add or remove only a single endpoint atom
in either direction.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Smooth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {k n D : ℕ}

private theorem rising (h : n < 2 * k) : 2 * n.choose k ≤ (n + 1).choose k := by
  obtain _|k := k
  · omega
  have hu : n.choose (k+1) ≤ n.choose k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.choose_succ_succ']
  omega

private theorem falling (h : 2 * k ≤ n) : (n + 1).choose k ≤ 2 * n.choose k := by
  obtain _|k := k
  · simp
  have hu : n.choose k ≤ n.choose (k+1) := Nat.choose_le_succ_of_lt_half_left (by omega)
  rw [Nat.choose_succ_succ']
  omega

private theorem binomial (hk : D ^ 2 ≤ 3 * k + 1) (n : ℕ) : D * n.choose k ≤ 2 ^ n := by
  have hc : D * (2*k).choose k ≤ 2 ^ (2*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, pow_mul (2 : ℕ) 2 k]
    exact (Nat.mul_le_mul_right (k.centralBinom ^ 2) hk).trans (CrestCount.central_sq k)
  rcases le_total n (2*k) with hn | hn
  · induction hn using Nat.decreasingInduction with
    | self => exact hc
    | of_succ i hi ih =>
      apply Nat.le_of_mul_le_mul_right _ (by decide : (0 : ℕ) < 2)
      rw [← pow_succ, Nat.mul_assoc, Nat.mul_comm (i.choose k)]
      exact (Nat.mul_le_mul_left _ (rising hi)).trans ih
  induction n, hn using Nat.le_induction with
  | base => exact hc
  | succ i hi ih =>
    exact (Nat.mul_le_mul_left D (falling hi)).trans
      (by rw [pow_succ, Nat.mul_left_comm]; omega)

/-- The CDF increments are point masses of the waiting time. -/
theorem cdf_step (k n : ℕ) :
    waitAvg (k+1) (finishBy (n+1)) 0 - waitAvg (k+1) (finishBy n) 0 =
      (n.choose k : ℝ) * ((2 : ℝ) ^ (n+1))⁻¹ := by
  rw [waitAvg_finishBy, waitAvg_finishBy, bmass, bmass, sum_filter, sum_filter,
    Kraw.sum_words_cons, ← sum_add_distrib, ← sum_sub_distrib, ← Binary.bin_card,
    ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun w hw => ?_
  rw [show ones (true :: w) = ones w + 1 by simp [ones],
    show ones (false :: w) = ones w by simp [ones], List.length_cons, List.length_cons,
    mem_allWords.mp hw, pow_succ, mul_inv]
  split_ifs <;> first | omega | ring

private theorem cdf_bound (hk : D ^ 2 ≤ 3 * k + 1) (hd : 0 < D) (n : ℕ) :
    waitAvg (k+1) (finishBy (n+1)) 0 - waitAvg (k+1) (finishBy n) 0 ≤ 1 / (2 * D : ℝ) := by
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr hd
  rw [cdf_step, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), pow_succ, one_mul]
  have h : (D : ℝ) * (n.choose k : ℝ) ≤ 2 ^ n := by exact_mod_cast binomial hk n
  linarith only [h]

theorem cdf_move (hk : D ^ 2 ≤ 3 * k + 1) (hd : 0 < D) (n a : ℕ) :
    waitAvg (k+1) (finishBy (n+a)) 0 ≤
      waitAvg (k+1) (finishBy n) 0 + (a : ℝ) / (2 * D : ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc, Nat.cast_succ, add_div]
    linarith only [ih, cdf_bound hk hd (n+a)]

noncomputable def atom (n t : ℕ) : ℝ := if t = n then 1 else 0

theorem atom_test (n : ℕ) : ForecastTest (atom n) := by
  intro t
  rw [atom]
  split <;> norm_num

private theorem atom_le (hk : D ^ 2 ≤ 3 * k + 1) (hd : 0 < D) (n : ℕ) :
    waitAvg (k+1) (atom n) 0 ≤ 1 / (2 * D : ℝ) := by
  cases n with
  | zero =>
    have h : atom 0 = finishBy 0 := by funext t; simp [atom,finishBy]
    rw [h, waitAvg_finishBy]
    simp [bmass, allWords]
    positivity
  | succ n =>
    refine le_trans (le_of_eq ?_) (cdf_bound hk hd n)
    rw [waitAvg, waitAvg, waitAvg, ← ((finishBy_test _).summable _ _).tsum_sub
      ((finishBy_test _).summable _ _)]
    refine tsum_congr fun w => ?_
    simp only [← mul_sub, finishBy, atom]
    split_ifs <;> first | omega | simp

private theorem add_atom {F G : ℕ → ℝ} (hf : ForecastTest F) (hg : ForecastTest G)
    (hk : D ^ 2 ≤ 3 * k + 1) (hd : 0 < D) (t u n : ℕ)
    (h : ∀ i, F (t+i) ≤ G (u+i) + atom n i) :
    waitAvg (k+1) F t ≤ waitAvg (k+1) G u + 1 / (2 * D : ℝ) := by
  refine le_trans ?_ (add_le_add le_rfl (atom_le hk hd n))
  rw [waitAvg, waitAvg, waitAvg, ← (hg.summable _ _).tsum_add ((atom_test _).summable _ _)]
  refine (hf.summable _ _).tsum_le_tsum (fun w => ?_)
    ((hg.summable _ _).add ((atom_test _).summable _ _))
  simp only [Nat.zero_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

theorem window_step {h : ℕ} (hh : 234100000 ≤ h) (K t : ℕ) :
    |waitAvg h (clockWindow K) (t+1) - waitAvg h (clockWindow K) t| ≤ 1 / 53000 := by
  obtain _|k := h
  · omega
  have hk : 26500 ^ 2 ≤ 3 * k + 1 := by omega
  have hf := clockWindow_test K
  have h₁ := add_atom hf hf hk (by decide) (t+1) t (2*K - (t+1+70380)) (by
    intro i
    unfold clockWindow atom
    split_ifs <;> first | omega | norm_num)
  have h₂ := add_atom hf hf hk (by decide) t (t+1) (2*K + 170000 - t) (by
    intro i
    unfold clockWindow atom
    split_ifs <;> first | omega | norm_num)
  norm_num at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem window_dist {h : ℕ} (hh : 234100000 ≤ h) (K : ℕ) {s t R : ℕ}
    (h₁ : t ≤ s + R) (h₂ : s ≤ t + R) :
    |waitAvg h (clockWindow K) s - waitAvg h (clockWindow K) t| ≤ (R : ℝ) / 53000 := by
  have step (t n : ℕ) : |waitAvg h (clockWindow K) (t+n) - waitAvg h (clockWindow K) t| ≤
      (n : ℝ) / 53000 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, Nat.cast_succ, add_div, add_comm (_/53000 : ℝ)]
      exact (abs_sub_le _ (waitAvg h (clockWindow K) (t+n)) _).trans
        (add_le_add (window_step hh _ _) ih)
  rcases le_total t s with ht | hs
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
    exact (step t n).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [abs_sub_comm]
  exact (step s n).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num))

#print axioms cdf_move
#print axioms window_dist

end CollatzLocal.Narrow.Fourth.Smooth
end


