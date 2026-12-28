module
public import D37SlideEnds
public import D37SlidePeak

/-! A bounded continuation for a fixed clock and a primitive conductor.
The frequency lives at the full remaining depth until reduction. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Narrow.Slide
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

variable {k : Fin 8} {H i Q s b l K : ℕ}

def spin (b : ℕ) (y : ResidueGroup Q) (t j : ℕ) :=
  residueReduction (Nat.sub_le Q j) (3^b * (y * (2⁻¹)^t))

theorem next_spin (b : ℕ) (y : ResidueGroup Q) (t j : ℕ) :
    spin b y t j * 2⁻¹ = spin b y (t+1) j := by
  have h := red_pow (Nat.sub_le Q j) 1
  rw [pow_one,pow_one] at h
  rw [spin,spin,pow_succ,← mul_assoc y,← mul_assoc (3^b) (y * 2⁻¹ ^ t) (2⁻¹),map_mul (residueReduction _) _ (2⁻¹),h]

theorem shift_spin (b : ℕ) (y : ResidueGroup Q) (t j : ℕ) :
    pieceEnd H i k (Q-j-1) (residueReduction (Nat.sub_le (Q-j) 1) (spin b y t j)) =
    pieceEnd H i k (Q-(j+1)) (spin b y t (j+1)) := by
  rw [spin,spin,residueReduction_residueReduction]
  have he (m n : ℕ) (e : m = n) (hm : m ≤ Q) (hn : n ≤ Q) (z : ResidueGroup Q) :
      pieceEnd H i k m (residueReduction hm z) = pieceEnd H i k n (residueReduction hn z) := by
    subst n
    rfl
  exact he _ _ (Nat.sub_sub ..) _ _ _

theorem phase_spin (e : s+b = Q) (y : ResidueGroup Q) (t j : ℕ) (hj : j ≤ Q) :
    fxChar (Q-j) (-(spin b y (t+1) j)) =
    Residual.turn (residueReduction (by omega : s ≤ Q) y) t j := by
  rw [spin,← map_neg (residueReduction _),← char_lower (Nat.sub_add_cancel hj),
    mul_neg,mul_left_comm (3^j),← mul_neg,char_lower e,Residual.turn]
  rw [map_neg (residueReduction _),map_mul (residueReduction _),map_pow,map_ofNat,
    map_mul (residueReduction _),red_pow]

def flow (H i : ℕ) (k : Fin 8) (b : ℕ) (y : ResidueGroup Q) (t j : ℕ) : ℂ :=
  if H+t ≤ (Calendar.first k).date then
    pieceEnd (H+t) (i+j) k (Q-j) (spin b y t j)
  else 0

theorem early_empty {k : Fin 8} {u : ℕ} (h : u < (Calendar.first k).low)
    (x : ResidueGroup Q) : pieceEnd (Calendar.first k).date u k Q x = 0 := by
  have he : endings (Calendar.first k).date u k = ∅ := by
    simp [endings,allWords,ones,not_le.mpr h]
  simp [pieceEnd,refHead,headLaw,he,lawFT,fxDft]

theorem flow_zero (H i : ℕ) (k : Fin 8) (b : ℕ) (y : ResidueGroup Q)
    (t : ℕ) (ht : (Calendar.first k).date < t) (j : ℕ) : flow H i k b y t j = 0 :=
  ite_eq_right (by omega)

theorem flow_frame (e : s+b = Q) (hs : 1560 ≤ i+Q) (hy : i+s+l ≤ (Calendar.first k).low)
    (H : ℕ) (y : ResidueGroup Q) :
    Frame (residueReduction (by omega : s ≤ Q) y) l (Calendar.first k).date (flow H i k b y) := by
  have hu : (Calendar.first k).low ≤ 1560 := by
    have hr : ∀ a, (Calendar.first a).low ≤ 1560 := by decide +kernel
    exact hr _
  constructor
  · intro t j hj
    rcases lt_trichotomy (H+t) (Calendar.first k).date with hl|hl|hl
    · have hjq : j < Q := by omega
      have h := end_step hl (by omega : 0 < Q-j) (by omega : 1560 ≤ i+j+(Q-j))
        (spin b y t j)
      rw [next_spin,phase_spin e y t j hjq.le,shift_spin] at h
      have he : H+(t+1) ≤ (Calendar.first k).date := by omega
      simp only [flow,ite_eq_left hl.le,ite_eq_left he]
      exact h
    · simp only [flow,ite_self,ite_eq_right
        (by omega : ¬H+(t+1) ≤ (Calendar.first k).date),hl,
        early_empty (by omega : i+j < (Calendar.first k).low),mul_zero,add_zero]
    simp only [flow,ite_eq_right (not_le.mpr hl),ite_eq_right
      (by omega : ¬H+(t+1) ≤ (Calendar.first k).date),mul_zero,add_zero]
  · intro t j _
    rw [flow]
    split
    · exact end_bound _ _ _ (by omega) _
    norm_num
  intro t ht j _
  rw [flow_zero H i k b y t ht j,norm_zero]
  exact (steep_pos _).le

theorem start_flow (H i : ℕ) (k : Fin 8) (b : ℕ) (y : ResidueGroup Q)
    (ht : H ≤ (Calendar.first k).date) :
    flow H i k b y 0 0 = pieceEnd H i k Q (3^b*y) := by
  simp [flow,spin,ht,residueReduction_self]

theorem piece_end_small (hc : ArcCover) (hw : Width K l) (e : s+b = Q)
    (hs : 1560 ≤ i+Q) (hy : i+s+l ≤ (Calendar.first k).low)
    (ht : H ≤ (Calendar.first k).date) {y : ResidueGroup Q} (hu : IsUnit y) :
    ‖pieceEnd H i k Q (3^b*y)‖ ≤ min 1 (steepBound (min s K)) := by
  rw [← start_flow _ _ _ _ _ ht]
  exact (flow_frame e hs hy H y).window hc hw (hu.map _) (flow_zero H i k b y)

#print axioms phase_spin
#print axioms flow_frame
#print axioms piece_end_small
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
