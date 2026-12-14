module

public import Level.Count.Selection.SelectNative
public import Level.Count.Selection.SelectBands
public import Level.Count.Selection.SelectScore

/-!
# Entrance selection from estimates on individual bands
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens Five

set_option exponentiation.threshold 2500

variable {D : ℕ} {K : ℕ → ℕ}

theorem select_score_energy (hk : Monotone K) (H : ℕ → ResidueGroup D → ℝ) (n : ℕ) :
    residueAvg D (fun x => nativeScore (selectBands K H n) x ^ 2) ≤
      ∑ i ∈ range n, bandScale (K (i+1)) ^ 2 *
        residueAvg D (fun x => detail (K i) (K (i+1)) (H i) x ^ 2) := by
  have he : nativeScore (selectBands K H n) = selectBands K (fun i => nativeScore (H i)) n := by
    unfold selectBands
    rw [nativeScore_sum (range n) (fun i => detail (K i) (K (i+1)) (H i))]
    simp only [detail_nativeScore]
  rw [he, select_bands_energy hk]
  exact sum_le_sum fun i _ => score_band_bound (hk (Nat.le_succ i)) _

theorem select_score_split (K : ℕ → ℕ) (H : ℕ → ResidueGroup D → ℝ) (n : ℕ)
    (hk : K n = D) (x : ResidueGroup D) :
    nativeScore (H n) x - proj (K 0) (nativeScore (H n)) x =
      nativeScore (selectBands K H n) x + nativeScore (selectTail K H n) x := by
  have he : (fun y => H n y - proj (K 0) (H n) y) =
      fun y => selectBands K H n y + selectTail K H n y := by
    funext y
    simpa only [detail, hk, proj_self] using select_telescope K H n y
  rw [proj_nativeScore]
  change (fun z => nativeScore (H n) z - nativeScore (proj (K 0) (H n)) z) x = _
  rw [← nativeScore_sub, he]
  simp only [nativeScore, proj_add]
  ring

/-- The final member H n is the actual forecast. H i for i < n keeps
the enlarged offset test only through the bit cut for band i. -/
structure NativeBandBounds (K : ℕ → ℕ) (H : ℕ → ResidueGroup 2359 → ℝ) (n : ℕ) : Prop where
  order : Monotone K
  first : K 0 = 559
  last : K n = 2359
  nested : ∀ i < n, ∀ x, H (i + 1) x ≤ H i x
  initial : 8.2 - 0.0000000004 ≤ residueAvg 2359 (H 0)
  loss : residueAvg 2359 (H 0) - residueAvg 2359 (H n) ≤ 0.0000000004
  cap : ∀ x, proj 2003 (H n) x ≤ 0.376 * 136
  energy : (∑ i ∈ range n, bandScale (K (i+1)) ^ 2 *
      residueAvg 2359 (fun x => detail (K i) (K (i+1)) (H i) x ^ 2)) ≤ 0.041750169 ^ 2

theorem NativeBandBounds.score {H : ℕ → ResidueGroup 2359 → ℝ} {n : ℕ}
    (h : NativeBandBounds K H n) :
    NativeScore (nativeScore (H n)) (nativeScore (selectBands K H n))
      (nativeScore (selectTail K H n)) := by
  refine ⟨?_, nativeScore_cap h.cap, ?_, (select_score_energy h.order H n).trans h.energy, ?_⟩
  · rw [nativeScore_mean]
    linarith only [h.initial, h.loss]
  · simpa only [h.first] using select_score_split K H n h.last
  · refine (nativeScore_abs _).trans ?_
    linarith only [h.loss, select_tail_abs K H n h.nested]

theorem select600_of_bands {H : ℕ → ResidueGroup 2359 → ℝ} {n : ℕ} {Good : ℕ → Prop}
    (h : NativeBandBounds K H n)
    (hgood : ∀ t : ℕ, t < 3 ^ 2400 → t % 3 ^ 41 = 23967703934892055739 →
      5.765 ≤ nativeScore (H n) (upperFine t) → Good t) :
    ∃ C F : Finset ℕ, 138 * 3 ^ 559 ≤ 10000 * C.card ∧
      (∀ y ∈ C, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) ∧
      (∀ y ∈ C, 512 * #{v ∈ range (3 ^ 1800) | y + 3 ^ 600 * v ∉ F} ≤ 3 ^ 1800) ∧
      (∀ t ∈ F, t < 3 ^ 2400 ∧ Good t) :=
  select600_of_score h.score hgood

end CollatzLocal.Narrow
end
