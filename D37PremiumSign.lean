module
public import D37SlideFlow
public import D37SlidePrice
public import D37AnchorProfile

/-! A signed window has the same angular estimate as a full window.
After the conductor is exhausted its absolute value is at most one.
Past the deadline it is minus the unmarked transform. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide
open Finset CollatzPosDens Five.Marked
noncomputable section
set_option maxHeartbeats 2800000
variable {s l H : ℕ} {x : ResidueGroup s} {F : ℕ → ℕ → ℂ}

theorem capped (hs : 176 ≤ s) : steepBound s = steepBound 176 := by
  have hg : gain s = 0 := by unfold gain; split_ifs <;> omega
  rw [steepBound,steepBound,shortBound,shortBound,min_eq_left (by omega : 180 ≤ s+4),hg]
  rfl

theorem Frame.rich (h : Frame x l H F) (hc : ArcCover) (hw : Width 176 l)
    (hx : IsUnit x) (u : ℕ) : ‖F u 0‖ ≤ steepBound s := by
  rcases le_total s 176 with ht|ht
  · exact h.near hc hw ht hx u
  induction s,ht using Nat.le_induction generalizing F u with
  | base => exact h.near hc hw le_rfl hx u
  | succ s hs ih =>
    have outer (t : ℕ) (ht : H < t) : ‖F t 0‖ ≤ steepBound (s+1) :=
      h.tail t ht 0 (by omega)
    by_cases hu : H < u
    · exact outer u hu
    obtain ⟨w, -, hwmax⟩ := exists_max_image (range (H+1)) (fun t => ‖F t 0‖)
      (nonempty_range_iff.mpr (by omega))
    refine (hwmax u (mem_range.mpr (by omega))).trans ?_
    have ht := h.half w 0 (by omega)
    have hm : ‖F (w+1) 1‖ ≤ steepBound (s+1) := by
      have hy : IsUnit (gridFreq x 0 1) := (unit_shift hx _).map _
      have hb := ih (h.move 0 1 (by omega)) hy (w+1)
      rw [capped (by omega : 176 ≤ s+1),← capped hs]
      simpa only [zero_add,Nat.add_zero] using hb
    rcases le_or_gt (w+1) H with hl|hl
    · linarith only [ht,hm,hwmax (w+1) (mem_range.mpr (by omega))]
    linarith only [ht,hm,outer (w+1) hl]

def signedFrame (x : ResidueGroup s) (F : ℕ → ℕ → ℂ) (t j : ℕ) :=
  2*F t j - future 1 x t j

theorem baseline (hc : ArcCover) (hx : IsUnit x) (t j : ℕ) (hj : j ≤ s) :
    ‖future 1 x t j‖ ≤ steepBound (s-j) ∧ ‖future 1 x t j‖ ≤ 1 := by
  rw [future_before _ _ _ _ hj,one_pow,one_mul]
  exact ⟨hc.small (by simp) (by norm_num) _ ((unit_shift hx _).map _),
    clock_unit (by simp) _ _⟩

theorem Frame.sign (h : Frame x l H F) (hc : ArcCover) (hx : IsUnit x)
    (hz : ∀ t, H < t → ∀ j, F t j = 0)
    (hc' : ∀ t j, s ≤ j → j ≤ s+l → ‖2*F t j-1‖ ≤ 1) :
    Frame x l H (signedFrame x F) := by
  have step (t j : ℕ) (hj : j < s+l) :
      2*signedFrame x F t j = signedFrame x F (t+1) j +
      Five.Residual.turn x t j * signedFrame x F (t+1) (j+1) := by
    unfold signedFrame
    rw [mul_sub,h.step t j hj,future_step (by simp : ‖(1:ℂ)‖ = 1)]
    ring
  have after_dead (t j : ℕ) (ht : H < t) : ‖signedFrame x F t j‖ = ‖future 1 x t j‖ := by
    simp only [signedFrame,hz t ht j,mul_zero,zero_sub,norm_neg]
  refine ⟨step,?_,fun t ht j hj => (after_dead t j ht).trans_le (baseline hc hx t j hj.le).1⟩
  intro t j hj
  suffices ∀ d t j : ℕ, H < t+d → j ≤ s+l → ‖signedFrame x F t j‖ ≤ 1 from
    this (H+1) t j (by omega) hj
  intro d
  induction d with
  | zero =>
    intro t j ht hj
    rcases le_total j s with ha|ha
    · exact (after_dead t j ht).trans_le (baseline hc hx t j ha).2
    rw [signedFrame,future_after _ _ _ _ ha,show after 1 = 1 by norm_num [after],one_pow,one_pow,one_mul]
    exact hc' _ _ ha hj
  | succ d ih =>
    intro t j ht hj
    rcases le_or_gt s j with ha|ha
    · rw [signedFrame,future_after _ _ _ _ ha,show after 1 = 1 by norm_num [after],one_pow,one_pow,one_mul]
      exact hc' _ _ ha hj
    have hh := norm_add_le (signedFrame x F (t+1) j)
      (Five.Residual.turn x t j * signedFrame x F (t+1) (j+1))
    rw [← step _ _ (by omega),norm_mul,Complex.norm_ofNat,norm_mul,
      Five.Residual.turn,fxChar_norm_eq_one,one_mul] at hh
    linarith only [hh,ih (t+1) j (by omega) hj,ih (t+1) (j+1) (by omega) (by omega)]

theorem Frame.center (h : Frame x l H F) (hc : ArcCover) (hx : IsUnit x)
    (hw : Width 176 l) (hs : s ≤ 800)
    (hz : ∀ t, H < t → ∀ j, F t j = 0)
    (hc' : ∀ t j, s ≤ j → j ≤ s+l → ‖2*F t j-1‖ ≤ 1) :
    2*‖F 0 0‖ ≤ (SlideRaw.token s:ℝ)/10^10 + (AnchorRaw.basic s:ℝ)/AnchorRaw.S := by
  have hs' := h.sign hc hx hz hc'
  have he : ‖signedFrame x F 0 0‖ ≤ (SlideRaw.token s:ℝ)/10^10 := by
    have hmin : steepBound s = steepBound (min s 176) := by
      rcases le_total s 176 with ha|ha
      · rw [min_eq_left ha]
      rw [min_eq_right ha,capped ha]
    have hz' := hs'.rich hc hw hx 0
    rw [hmin] at hz'
    have hk := scalar (le_refl s) (le_refl 176)
    rw [show SlideRaw.token (min s 176) = SlideRaw.token s by
      unfold SlideRaw.token
      rw [show min 176 (min s 176) = min 176 s by omega]] at hk
    exact (le_min (hs'.bound _ _ (by omega)) hz').trans hk
  have ho : future 1 x 0 0 = refLawDft s x := by
    rw [future_first,clock,← dft_one]
    simp
  have heq : 2*F 0 0 = signedFrame x F 0 0 + refLawDft s x := by
    rw [signedFrame,ho,sub_add_cancel]
  rw [← Complex.norm_ofNat (n:=2), ← norm_mul,heq]
  exact (norm_add_le ..).trans (add_le_add he (Anchor.basic_bound hs x hx))

#print axioms Frame.rich
#print axioms Frame.sign
#print axioms Frame.center
end
end CollatzLocal.Narrow.Slide
end
