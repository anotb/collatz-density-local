module

public import DensityShort

/-!
# Charging the multiplier barrier once

Safe prefixes of increasing lengths give a decreasing family of
forecasts at the ambient trit depth. The differences in their means
telescope to the single terminal omission probability.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Density

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Relax.Paid

variable {q h k : ℕ}

private theorem safe_free (H : ℕ) : BPrefixFree (safeHeads (2^36) H) :=
  bPrefixFree_of_length (fun _ hw => (mem_safeHeads.mp hw).1)

private theorem safe_count (hh : h ≤ q) (w : BWord) (hw : w ∈ safeHeads (2^36) h) :
    ones w ≤ q := (ones_le_length w).trans ((mem_safeHeads.mp hw).1.trans_le hh)

private theorem kept_mass (hq : h ≤ q) :
    residueAvg q (kept q h) = bmass (safeHeads (2^36) h) :=
  residueAvg_sum_bT_refDensity _ (safe_count hq)

private theorem kept_anti (hk : h ≤ k) (hq : k ≤ q) (x : ResidueGroup q) :
    kept q k x ≤ kept q h x := by
  refine refHead_mono (safe_free h) (safe_free k) (safe_count hq) ?_ x
  intro w hw
  obtain ⟨he,hs⟩ := mem_safeHeads.mp hw
  have hu := List.take_prefix h w
  exact ⟨w.take h, mem_safeHeads.mpr ⟨by rw [List.length_take, he, min_eq_left hk],
    hs.prefix hu⟩, hu⟩

private theorem schedule : ∀ i ∈ range 18,
    shortCut i ≤ shortCut (i+1) ∧ shortCut (i+1) ≤ 1200 ∧
    shortBits i ≤ shortBits (i+1) ∧ shortBits (i+1) ≤ 10000 := by decide +kernel

private theorem cut_mono : Monotone shortCut := by
  apply monotone_nat_of_le_succ
  intro i
  rcases lt_or_ge i 18 with h | h
  · exact (schedule i (mem_range.mpr h)).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 18]
  exact le_rfl

noncomputable def forecast (q : ℕ) : ℕ → ResidueGroup q → ℝ
  | 0 => refDensity q
  | i+1 => kept q (shortBits (i+1))

private theorem forecast_anti (hq : 10000 ≤ q) (i : ℕ) (hi : i < 18) (x : ResidueGroup q) :
    forecast q (i+1) x ≤ forecast q i x := by
  obtain ⟨_,_,hh,hH⟩ := schedule i (mem_range.mpr hi)
  rw [forecast]
  cases i with
  | zero => exact sum_bT_refDensity_le (safe_free _) (safe_count (hH.trans hq)) x
  | succ i => exact kept_anti hh (hH.trans hq) x

private theorem cost_sum (i : ℕ) :
    ∑ j ∈ range i, (shortCost j : ℝ) / 2^120 = (shortTotal i : ℝ) / 2^120 := by
  induction i with
  | zero => simp [shortTotal]
  | succ i ih => rw [sum_range_succ, ih, shortTotal, Nat.cast_add, add_div]

private theorem priced (hp : Relax.Profile) (hq : 10000 ≤ q) (i : ℕ) (hi : i < 18) :
    residueAvg q (fun x => detail (shortCut i) (shortCut (i+1)) (forecast q (i+1)) x ^ 2) ≤
      (shortCost i : ℝ) / 2^120 := by
  obtain ⟨hm,hn,_,hh⟩ := schedule i (mem_range.mpr hi)
  rw [forecast, shortCost, Nat.cast_pow, show (120 : ℕ) = 60 * 2 by decide, pow_mul, ← div_pow]
  exact short_energy hp hm (hn.trans (le_trans (by decide : 1200 ≤ 10000) hq))
    hh (hh.trans hq)

theorem short (hp : Relax.Profile) (hq : 10000 ≤ q) :
    BandBound 0 1200 (refDensity q) 7980 (2 * (1 / 2^36)) := by
  let b (i : ℕ) := residueAvg q (forecast q i) - residueAvg q (forecast q (i+1))
  have h := error_bands shortCut (forecast q) (fun i => forecast q (i+1))
    (fun i => (shortCost i : ℝ) / 2 ^ 120) b (fun _ => 0) 18 cut_mono (priced hp hq)
    (fun i hi => by
      refine (residueAvg_abs_detail_le _ _ _).trans_eq ?_
      have he (x : ResidueGroup q) :
          |forecast q i x - forecast q (i+1) x| =
            forecast q i x - forecast q (i+1) x :=
        abs_of_nonneg (sub_nonneg.mpr (forecast_anti hq i hi x))
      simp only [he, residueAvg_sub, b])
    (fun i hi => by simp)
  refine h.mono ?_ ?_
  · rw [cost_sum, div_le_iff₀ (by positivity)]
    exact_mod_cast short_verified
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [add_zero, b]
  rw [sum_range_sub' (fun i => residueAvg q (forecast q i)),
    forecast, residueAvg_refDensity, show forecast q 18 = kept q (shortBits 18) from rfl]
  have hh := (schedule 17 (by decide)).2.2.2
  have he : residueAvg q (kept q (shortBits 18)) = bmass (safeHeads (2^36) (shortBits 18)) :=
    kept_mass (h := shortBits 18) (hh.trans hq)
  rw [he]
  exact head_omitted_le _ (by norm_num)

#print axioms short

end CollatzLocal.Narrow.Fourth.Density
end

