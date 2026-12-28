module
public import D37AnchorCore
public import D37AnchorFactors
public import D37VariationRenew
public import Level.Five.GateNarrowDelayed

/-! The residual conductor, the signed delayed mark and the late-clock
alternative are priced in the same units. -/
@[expose] public section
namespace CollatzLocal.Narrow.Anchor
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked
open DensityRoute.Port _root_.CollatzLocal.AnchorRaw
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6000
variable {s d n a b j : ℕ} {x : ResidueGroup s}

theorem scale_pos : 0 < (AnchorRaw.S:ℝ) := by unfold AnchorRaw.S; positivity

private theorem early_part (h : goodEarly a b j s)
    (hc : earlyWeight a b j (min s 145) ≤ Relax.weight s) :
    (S:ℝ) ≤ (basic s:ℝ)*Relax.weight s := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  have hd : 0 < (earlyDen j (min s 145):ℝ) := by unfold earlyDen; positivity
  rw [earlyWeight,← mul_div_assoc,le_div_iff₀ hd]
  exact_mod_cast (show S * earlyDen j (min s 145) ≤ basic s * earlyNum a b j (min s 145) from h)

theorem basic_bound (hs : s ≤ 800) (x : ResidueGroup s) (hx : IsUnit x) :
    ‖refLawDft s x‖ ≤ (basic s:ℝ)/S := by
  apply (Variation.shortProfile s x hx).trans
  rw [div_le_div_iff₀ (Relax.weight_pos s) scale_pos,one_mul]
  rcases basic_ledger s (by omega) with h|h|h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ((selectLow_le hs).trans
      (le_max_left _ _ : unmarkedWeight s ≤ Relax.weight s)) (Nat.cast_nonneg _))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast h
  · exact early_part h (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact early_part h (le_trans (le_max_left _ _)
      ((le_max_right _ _).trans (le_max_right _ _)))
  exact early_part h (le_trans (le_max_right _ _)
    ((le_max_right _ _).trans (le_max_right _ _)))

theorem residual (hs : s ≤ 800) (hx : IsUnit x) (d : ℕ) (t : ℕ) :
    ‖tail x d t‖ ≤ (basic (s-d):ℝ)/S :=
  tail_price hx (basic_bound (by omega)) t

theorem sign_basic (hs : s ≤ 800) (hx : IsUnit x) (d n : ℕ) :
    ‖signed x n d‖ ≤ (basic (s-d):ℝ)/S := by
  have hp : 0 < (basic (s-d):ℝ)/S := div_pos (Nat.cast_pos.mpr
    (signed_prices _ (by omega))) scale_pos
  simpa only [mul_one] using signed_price (residual hs hx d) hp (M:=1)
    (fun _ hf => hf.norm_core_le_one ..) n

theorem sign_slow (hs : s ≤ 800) (hx : IsUnit x) (d n : ℕ) :
    ‖signed x n d‖ ≤ (delayed s (s-d):ℝ)/S := by
  unfold delayed
  split
  next h =>
    let k := s-d
    have hk : k ≤ 80 := h.1
    have hq : s ≤ 525 := h.2.1
    have hl : k < s := h.2.2
    have hd : s-k = d ∨ s < d := by unfold k; omega
    have hb := delay_ledger hk s (by omega) hl
    rcases hb with hh | hh
    · exact (sign_basic hs hx d n).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) scale_pos.le)
    have hpos : 0 < (basic k:ℝ)/S := div_pos
      (Nat.cast_pos.mpr (signed_prices _ (by omega))) scale_pos
    let C := chosenDelay k s
    let W := (selectLow (s+9):ℝ)/2^96
    have hw : 0 < W := div_pos (Nat.cast_pos.mpr (selectLow_pos (by omega))) (by positivity)
    have hfinal : ((basic k:ℝ)/S) * (C/W) ≤ (slot (slow k) s:ℝ)/S := by
      have hr : (basic k:ℝ) * (delayLine (delayIndex k)).price s * 2^64 ≤
          (slot (slow k) s:ℝ) * selectLow (s+9) := by exact_mod_cast hh
      change ((basic k:ℝ)/S) *
        (((delayLine (delayIndex k)).price s:ℝ)/2^32 / ((selectLow (s+9):ℝ)/2^96)) ≤ _
      have h1 : 0 < (selectLow (s+9):ℝ) := Nat.cast_pos.mpr (selectLow_pos (by omega))
      have h2 := scale_pos
      field_simp
      linarith only [hr]

    have hp (y : ResidueGroup s) (hy : IsUnit y) (f : ℕ → ℂ) (hf : Bounded f) :
        ‖core s (s-k) y f‖ ≤ C/W := by
      rw [le_div_iff₀ hw,mul_comm]
      exact (mul_le_mul_of_nonneg_right (selectLow_le (by omega : s+9 ≤ 800))
        (norm_nonneg _)).trans ((chosenDelay_ledger hk).bound Delayed.rows hl hq y hy f hf)
    apply le_trans _ hfinal
    rcases hd with he|he
    · apply signed_price (residual hs hx d) hpos
      intro f hf
      have hh' := hp x hx f hf
      rwa [he] at hh'
    have heq : basic k = S := by
      rw [show k=0 by omega]
      decide +kernel
    rw [heq,div_self scale_pos.ne',one_mul]
    apply marked_price he.le _ hx
    intro y hy f hf
    have hh' := hp y hy f hf
    rw [show s-k=s by omega] at hh'
    exact hh'
  exact sign_basic hs hx d n

theorem sign_marked (hs : s ≤ 800) (hx : IsUnit x) (hd : s ≤ d) (n : ℕ) :
    ‖signed x n d‖ ≤ (marked s:ℝ)/S := by
  refine (marked_price hd (arcMarked_bound hs) hx n).trans ?_
  rw [div_le_div_iff₀ (by positivity) scale_pos,mul_comm]
  exact_mod_cast marked_ledger s (by omega)

theorem sign_late (hc : ArcCover) (hs : s ≤ 800) (hx : IsUnit x)
    (hd : s+18 ≤ d) (n : ℕ) :
    ‖signed x n d‖ ≤ ((basic s + 2*SlideRaw.token s:ℕ):ℝ)/S := by
  have ht := delayed_peak hc hx hd n
  have he : SlideRaw.token (min s 176) = SlideRaw.token s := by
    unfold SlideRaw.token
    rw [show min 176 (min s 176) = min 176 s by omega]
  rw [he] at ht
  have hu := basic_bound hs x hx
  unfold signed
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,Complex.norm_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  unfold S at *
  push_cast at *
  linarith only [ht,hu]

theorem sign_top (hc : ArcCover) (hs : s ≤ 800) (hx : IsUnit x) (d n : ℕ) :
    ‖signed x n d‖ ≤ (AnchorRaw.top s d:ℝ)/S := by
  have h : ‖signed x n d‖ ≤
      ((if s ≤ d then min (delayed s (s-d)) (marked s) else delayed s (s-d):ℕ):ℝ)/S := by
    split
    next hd =>
      rcases min_choice (delayed s (s-d)) (marked s) with he|he
      · rw [he]
        exact sign_slow hs hx d n
      rw [he]
      exact sign_marked hs hx hd n
    exact sign_slow hs hx d n
  unfold AnchorRaw.top
  dsimp only
  split
  next hd =>
    rcases min_choice (if s ≤ d then min (delayed s (s-d)) (marked s) else delayed s (s-d))
      (basic s + 2*SlideRaw.token s) with he|he
    · rwa [he]
    rw [he]
    exact sign_late hc hs hx hd n
  exact h

#print axioms basic_bound
#print axioms sign_slow
#print axioms sign_top
end
end CollatzLocal.Narrow.Anchor
end
