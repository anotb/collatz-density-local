module

public import Level.Count.Comparison.ErrorTriangle
public import Level.Count.Comparison.ErrorCollision
public import Level.Count.Comparison.ErrorFourier
public import Level.Count.Comparison.ErrorBase

/-!
# Unmarked trit bands and the first crossing charge

A retained head at count d and conductor a uses the reference law at
depth a - d. The column norm can be charged by its exact diagonal and
offset moment, or by the aggregate drift bound. A change in the barrier
filter is charged only on the part of the conductor interval still ahead.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {q m n a H c : ℕ} {V : Finset BWord} {J : Finset ℕ}

noncomputable def refHead (q : ℕ) (V : Finset BWord) : ResidueGroup q → ℝ :=
  headLaw q V (fun d => refDensity (q - d))

theorem lawFT_ref {k : ℕ} (x : ResidueGroup k) :
    lawFT (refDensity k) x = refLawDft k x := by
  rw [lawFT, ← refLawDft_eq_refDensity, inv_mul_cancel_left₀
    (pow_ne_zero k (by norm_num : (3 : ℂ) ≠ 0))]

theorem ref_after_bound {d : ℕ} (ha : 0 < a) (haq : a ≤ q) (hd : d ≤ a)
    {ξ : ResidueGroup a} (hξ : IsUnit ξ) {z : ℝ}
    (hz : ∀ y : ResidueGroup (a-d), IsUnit y → ‖refLawDft (a-d) y‖ ≤ z) :
    ‖afterHead q H (fun i => refDensity (q - i))
      (3 ^ (q-a) * (ξ.val : ResidueGroup q)) d‖ ≤ z := by
  refine afterHead_bound ha haq hd hξ _ ?_
  have h (k r : ℕ) (hk : r ≤ k) (x : ResidueGroup k) :
      refLawDft k (3 ^ (k-r) * x) = refLawDft r (residueReduction hk x) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, refLawDft_three_pow_mul]
  intro y hy
  rw [lawFT_ref, h _ _ (Nat.sub_le_sub_right haq d)]
  exact hz _ (hy.map _)

/-- Exact moment at a retained count, before any numerical upper bound. -/
noncomputable def countMoment (n H : ℕ) (V : Finset BWord) (d : ℕ) : ℝ :=
  (∑ w ∈ V with ones w = d, ((3 : ℝ) ^ n / 2 ^ H + 2 * (boff w : ℝ))) / 2 ^ H

theorem ref_head_energy (hmn : m ≤ n) (hn : n ≤ q)
    (hV : V ⊆ allWords H) (hj : ∀ w ∈ V, ones w ∈ J)
    (hc : ∀ d ∈ J, d ≤ m) {z : ℕ → ℝ}
    (hz : ∀ d ∈ J, 0 ≤ z d)
    (hb : ∀ a, m < a → a ≤ n → ∀ d ∈ J,
      ∀ y : ResidueGroup (a-d), IsUnit y → ‖refLawDft (a-d) y‖ ≤ z d) :
    residueAvg q (fun y => detail m n (refHead q V) y ^ 2) ≤
      (∑ d ∈ J, z d * √(countMoment n H V d)) ^ 2 := by
  have hQ (d : ℕ) (hd : d ∈ J) := (hc d hd).trans (hmn.trans hn)
  refine error_triangle hmn hn _ J (headDensity n H V) z (countMoment n H V) hz
    (fun d _ => headEnergy_exact hV d) ?_
  intro a hma han ξ hξ
  change ‖lawFT (refHead q V) _‖ ≤ _
  rw [refHead, headLaw_group hV hj hQ _ (han.trans hn) ξ]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  have hhd := headDensity_fxDft_lift han (le_refl n) H V d ξ
  simp only [residueReduction_self] at hhd
  rw [norm_mul, mul_comm, errorAmp, hhd]
  exact mul_le_mul_of_nonneg_right (ref_after_bound (by omega) (han.trans hn)
    ((hc d hd).trans hma.le) hξ (hb a hma han d hd)) (norm_nonneg _)

theorem ref_head_drift (hmn : m ≤ n) (hn : n ≤ q) (hs : 3 ^ n ≤ 2 ^ H)
    (hv : V ⊆ safeHeads ((2 : ℝ) ^ c) H) (hj : ∀ w ∈ V, ones w ∈ J)
    (hc : ∀ d ∈ J, d ≤ m) (z : ℕ → ℝ)
    (hb : ∀ a, m < a → a ≤ n → ∀ d ∈ J,
      ∀ y : ResidueGroup (a-d), IsUnit y → ‖refLawDft (a-d) y‖ ≤ z d) :
    residueAvg q (fun y => detail m n (refHead q V) y ^ 2) ≤
      (1 + ((c : ℝ) + 0.585) / 0.376) * ∑ d ∈ J, z d ^ 2 := by
  have hQ (d : ℕ) (hd : d ∈ J) := (hc d hd).trans (hmn.trans hn)
  have hV : V ⊆ allWords H := fun _ hw => mem_allWords.mpr (mem_safeHeads.mp (hv hw)).1
  have hk : 0 ≤ ∑ d ∈ J, z d ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_comm (1 + _)]
  refine (head_sum_energy hmn hn _ H V J hk ?_).trans
    (mul_le_mul_of_nonneg_left (headEnergy_safe hs hv J) hk)
  intro a hma han ξ hξ
  refine ⟨_, headLaw_group hV hj hQ (fun i => refDensity (q - i)) (han.trans hn) ξ, ?_⟩
  exact sum_le_sum fun d hd => pow_le_pow_left₀ (norm_nonneg _)
    (ref_after_bound (by omega) (han.trans hn) ((hc d hd).trans hma.le) hξ (hb a hma han d hd)) 2

private theorem change_forecast {f g : ResidueGroup q → ℝ} {E R T : ℝ}
    (hc : BandBound m n g E R)
    (hd : residueAvg q (fun x => |detail m n (fun y => f y - g y) x|) ≤ T) :
    BandBound m n f E (T + R) := by
  obtain ⟨a, ha, hz, he, hr⟩ := hc
  refine ⟨a, ha, hz, he, ?_⟩
  have hp (x : ResidueGroup q) :
      |detail m n f x - a x| ≤
        |detail m n (fun y => f y - g y) x| + |detail m n g x - a x| := by
    rw [detail_sub]
    exact abs_sub_le _ _ _
  exact (residueAvg_mono hp).trans ((residueAvg_add _ _).trans_le (add_le_add hd hr))

/-- The term b i may use a comparison on the residual trits after
the first barrier crossing. Count omissions cost r i only on band i. -/
theorem error_bands (K : ℕ → ℕ) (T : ℕ → ResidueGroup q → ℝ)
    (P : ℕ → ResidueGroup q → ℝ) (E b r : ℕ → ℝ) (N : ℕ) (hm : Monotone K)
    (he : ∀ i < N, residueAvg q (fun x => detail (K i) (K (i + 1)) (P i) x ^ 2) ≤ E i)
    (hb : ∀ i < N, residueAvg q (fun x =>
      |detail (K i) (K N) (fun y => T i y - T (i + 1) y) x|) ≤ 2 * b i)
    (hr : ∀ i < N, residueAvg q (fun y => |T (i + 1) y - P i y|) ≤ r i) :
    BandBound (K 0) (K N) (T 0) (∑ i ∈ range N, E i)
      (2 * ∑ i ∈ range N, (b i + r i)) := by
  induction N generalizing K T P E b r with
  | zero => simpa using BandBound.empty (K 0) (T 0)
  | succ N ih =>
    have h := ih (fun i => K (i + 1)) (fun i => T (i + 1)) (fun i => P (i + 1))
      (fun i => E (i + 1)) (fun i => b (i + 1)) (fun i => r (i + 1))
      (fun _ _ h => hm (Nat.succ_le_succ h))
      (fun i hi => he (i + 1) (by omega)) (fun i hi => hb (i + 1) (by omega))
      (fun i hi => hr (i + 1) (by omega))
    have h₀ := BandBound.of_detail (hm (Nat.zero_le 1)) (T 1) (P 0)
      (he 0 (by omega)) (hr 0 (by omega))
    have h₁ := h₀.join (hm (Nat.zero_le 1)) (hm (by omega : 1 ≤ N+1)) h
    have h₂ := change_forecast h₁ (hb 0 (by omega))
    rw [sum_range_succ', sum_range_succ']
    exact h₂.mono (le_of_eq (by ring)) (le_of_eq (by ring))

end CollatzLocal.Narrow
end
