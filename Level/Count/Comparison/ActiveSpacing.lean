module

public import Level.Count.Comparison.LateSpacing

/-!
# The factor of two at an odd endpoint

Remove the last one from each word. The shorter words still have offsets
in a common interval of the same width. Test their sources against the
transfer of the removed bit. Its fair mass is exactly one half.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

private theorem final_bit_weight {q : ℕ} (t : ℕ) (u : BWord) (g : ResidueGroup q → ℝ) :
    rawTerm t u * |bT (q+1) q [true] g ((bsrc u t).num : ResidueGroup (q+1))| =
      rawTerm t (u ++ [true]) * |g ((bsrc (u ++ [true]) t).num : ResidueGroup q)| := by
  rw [bT_intCast (by rw [show ones [true] = 1 by rfl]), rawTerm_append, bsrc_append, mul_assoc]
  by_cases hv : BValid t u
  · have hn : ((bsrc u t).num : ℚ) = bsrc u t := (Rat.den_eq_one_iff _).mp hv
    rw [hn]
    by_cases hw : BValid (bsrc u t) [true]
    · simp only [ite_eq_left hw, abs_mul, abs_of_pos (show (0 : ℝ) < bwt [true] by
        exact Rat.cast_pos.mpr (bwt_pos [true])),
        rawTerm]
    simp only [ite_eq_right hw, abs_zero, rawTerm, zero_mul]
  simp only [rawTerm, ite_eq_right hv, zero_mul]

theorem odd_strip_spaced {t S D q : ℕ} {b a K : ℝ} {W : Finset BWord} (ht : 1 ≤ t)
    (ha : 0 ≤ a)
    (hw : ∀ w ∈ W, w.length = S ∧ ones w = D ∧ w.getLast? = some true ∧
      b ≤ (boff w : ℝ) ∧ (boff w : ℝ) ≤ b + a)
    (hk : a / 2 + 3 ^ (q + D) / 2 ^ S ≤ K) : Spaced q K t W := by
  intro g
  rcases W.eq_empty_or_nonempty with h | ⟨w₀, hw₀⟩
  · have hK : 0 ≤ K := le_trans (by positivity) hk
    rw [h, weigh, sum_empty, residueAvg_def]
    positivity
  have he (w : BWord) (h : w ∈ W) : w.dropLast ++ [true] = w := by
    obtain ⟨z, rfl⟩ := List.getLast?_eq_some_iff.mp (hw w h).2.2.1
    rw [List.dropLast_concat]
  have hs (u : BWord) (hu : u ++ [true] ∈ W) :
      u.length + 1 = S ∧ ones u + 1 = D := by
    obtain ⟨hl, hc, _⟩ := hw _ hu
    rw [List.length_append, List.length_singleton] at hl
    rw [ones_append, show ones [true] = 1 by rfl] at hc
    exact ⟨hl,hc⟩
  let r : ℝ := 3 ^ (D-1) / 2 ^ (S-1) * (1/2)
  have hP (u : BWord) (hu : u ∈ W.image List.dropLast) :
      u.length = S-1 ∧ ones u = D-1 ∧ b-r ≤ (boff u : ℝ) ∧ (boff u : ℝ) ≤ b-r+a := by
    obtain ⟨w, hm, rfl⟩ := mem_image.mp hu
    have hb : w.dropLast ++ [true] ∈ W := by rwa [he w hm]
    obtain ⟨hl, hc⟩ := hs _ hb
    have hl' : w.dropLast.length = S - 1 := by omega
    have hc' : ones w.dropLast = D - 1 := by omega
    have hoff : (boff w : ℝ) = boff w.dropLast + r := by
      conv_lhs => rw [← he w hm, boff_append]
      simp only [Rat.cast_add, Rat.cast_mul, bwt, Rat.cast_div, Rat.cast_pow, hl', hc']
      norm_num [boff,r]
    obtain ⟨_, _, _, h₁, h₂⟩ := hw w hm
    exact ⟨hl', hc', by linarith only [hoff,h₁], by linarith only [hoff,h₂]⟩
  have hK : a + 3 ^ (q + 1 + (D - 1)) / 2 ^ (S - 1) ≤ 2 * K := by
    obtain ⟨hl, hc⟩ := hs w₀.dropLast (by rwa [he w₀ hw₀])
    have hpow : (2 : ℝ) ^ S = 2 ^ (S - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [show q + 1 + (D - 1) = q + D by omega]
    rw [hpow, ← div_div] at hk
    linarith only [hk]
  have hinj : Set.InjOn List.dropLast (W : Set BWord) := by
    intro x hx y hy hxy
    exact (he x hx).symm.trans ((congrArg (fun z => z ++ [true]) hxy).trans (he y hy))
  have hx := strip_spaced ht ha hP hK (bT (q+1) q [true] g)
  rw [weigh, sum_image hinj, residueAvg_abs_bT (by rw [show ones [true] = 1 by rfl]),
    List.length_singleton, pow_one] at hx
  refine le_trans (le_of_eq ?_) (hx.trans_eq (by ring))
  refine sum_congr rfl fun w hm => ?_
  rw [final_bit_weight, he w hm]

end CollatzLocal.Narrow.Active
end
