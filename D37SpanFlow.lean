module
public import D37SpanPeak
public import D37SlideFlow

/-! The clock need only leave eighteen marks after the conductor. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal.Narrow.Slide _root_.CollatzLocal.Narrow.Slide.Cut
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 6000

variable {k : Fin 8} {H i Q s b : ℕ}

theorem end_mass (H i : ℕ) (k : Fin 8) (h : 1560 ≤ i+Q) (x : ResidueGroup Q) :
    ‖pieceEnd H i k Q x‖ ≤ bmass (endings H i k) := by
  refine le_trans (amp_le_mean (f:=refHead Q (endings H i k)) ?_ _) ?_
  · intro y
    unfold refHead headLaw
    exact sum_nonneg fun _ _ => bT_nonneg (fun _ => refDensity_nonneg _ _) _
  exact (residueAvg_sum_bT_refDensity _ (fun _ hv => (ends_bound hv).trans (by omega))).le

theorem flow_live (e : s+b = Q) (hs : 1560 ≤ i+Q) (hb : 118 ≤ b)
    (H : ℕ) (k : Fin 8) (y : ResidueGroup Q) :
    Live (residueReduction (by omega : s ≤ Q) y) ((Calendar.first k).date-H) (flow H i k b y) := by
  constructor
  · intro t j ht hj
    have hl : H+t < (Calendar.first k).date := by omega
    have hjq : j < Q := by omega
    have h := end_step hl (by omega : 0 < Q-j) (by omega : 1560 ≤ i+j+(Q-j))
      (spin b y t j)
    rw [next_spin,phase_spin e y t j hjq.le,shift_spin] at h
    have he : H+(t+1) ≤ (Calendar.first k).date := by omega
    simp only [flow,ite_eq_left hl.le,ite_eq_left he]
    exact h
  intro t j _
  rw [flow]
  split
  · exact end_bound _ _ _ (by omega) _
  norm_num

theorem flow_final (hs : 1560 ≤ i+Q) (hy : i+s+18 ≤ (Calendar.first k).low)
    (H b : ℕ) (y : ResidueGroup Q) :
    Final s ((Calendar.first k).date-H) (flow H i k b y) := by
  intro t j hj ht
  rw [flow]
  split
  next he =>
    rcases le_or_gt (s-j) 176 with hd|hd
    · rw [slack,ite_eq_left hd] at ht
      rw [min_eq_left hd]
      refine (end_mass _ _ _ (by omega) _).trans
        (small_mass (t:=(Calendar.first k).date-(H+t))
          (fun _ hw => (mem_filter.mp hw).1) ?_ hd (by omega))
      intro v hv
      have hu := (mem_filter.mp hv).2.1
      omega
    rw [slack,ite_eq_right (by omega : ¬s-j ≤ 176)] at ht
    rw [show H+t=(Calendar.first k).date by omega,early_empty (by omega),norm_zero]
    exact (steep_pos _).le
  rw [norm_zero]
  exact (steep_pos _).le

theorem piece_end_short (hc : ArcCover) (e : s+b = Q)
    (hs : 1560 ≤ i+Q) (hb : 118 ≤ b) (hy : i+s+18 ≤ (Calendar.first k).low)
    (ht : H ≤ (Calendar.first k).date) {y : ResidueGroup Q} (hu : IsUnit y) :
    ‖pieceEnd H i k Q (3^b*y)‖ ≤ min 1 (steepBound (min s 176)) := by
  refine le_min (end_bound H i k hs _) ?_
  rw [← start_flow _ _ _ _ _ ht]
  exact (flow_live e hs hb H k y).peak hc (hu.map _) (flow_final hs hy H b y) 0

#print axioms flow_live
#print axioms flow_final
#print axioms piece_end_short
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
