module
public import D37PremiumSign
public import D37PremiumCalc
public import D37AnchorPassed

/-! For the shorter entrance, every band up to 800 trits can use a
single unconditional column estimate. The diagonal factor varies by band. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Premium
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Narrow.Slide Hulls NoiseRaw
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 6500

variable {r a : ℕ} {x : Z}

theorem early_grid : ∀ r < 46, PremiumRaw.start r = mesh r ∧ mesh (r+1) ≤ 800 ∧
    0 < bound (r+1) ∧
    1000*(3*2^65*3^(mesh (r+1)))*bound (r+1) ≤ PremiumRaw.ceiling r * 2^(616+stop (r+1)) ∧
    ∀ k : Fin 8, 1253 ≤ (Calendar.first k).low := by
  decide +kernel

theorem after_unit {s b i Q : ℕ} (e : s+b = Q) (hs : 1560 ≤ i+Q) (H : ℕ)
    (k : Fin 8) (y : ResidueGroup Q) (t j : ℕ) (hj : s ≤ j) :
    ‖2*flow H i k b y t j-1‖ ≤ 1 := by
  unfold flow
  split
  · have hz : spin b y t j = 0 := by
      have hb : (3:ResidueGroup (Q-j))^b = 0 := by
        rw [show b = Q-j+(b-(Q-j)) by omega,pow_add,three_pow_self_residueGroup,zero_mul]
      rw [spin,map_mul,map_pow,map_ofNat,hb,zero_mul]
    have ho : ∀ v ∈ endings (H+t) (i+j) k, ones v ≤ Q-j := fun _ hv =>
      (ends_bound hv).trans (by omega)
    have hf : BPrefixFree (endings (H+t) (i+j) k) := bPrefixFree_of_length
      (n:=(Calendar.first k).date-(H+t)) (fun _ hv => mem_allWords.mp (mem_filter.mp hv).1)
    have he : pieceEnd (H+t) (i+j) k (Q-j) 0 =
        (bmass (endings (H+t) (i+j) k):ℂ) := by
      rw [pieceEnd,lawFT_zero]
      exact congrArg Complex.ofReal (residueAvg_sum_bT_refDensity _ ho)
    have hp : 0 ≤ bmass (endings (H+t) (i+j) k) := sum_nonneg fun _ _ => by positivity
    have hu := bmass_le_one hf
    rw [hz,he,show (2:ℂ) * ↑(bmass (endings (H+t) (i+j) k)) - 1 =
        ((2*bmass (endings (H+t) (i+j) k)-1:ℝ):ℂ) by simp,
      Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hp,hu]
  norm_num

theorem bound_early {s b i Q H : ℕ} {k : Fin 8}
    (hc : ArcCover) (e : s+b = Q) (hs : 1560 ≤ i+Q)
    (hy : i+s+120 ≤ (Calendar.first k).low) (ht : H ≤ (Calendar.first k).date)
    (ha : s ≤ 800) {y : ResidueGroup Q} (hu : IsUnit y) :
    ‖pieceEnd H i k Q (3^b*y)‖ ≤ (PremiumRaw.token s:ℝ)/10^10 := by
  rw [← start_flow _ _ _ _ _ ht]
  have hw : Width 176 120 := by unfold Width; decide +kernel
  have hh := (flow_frame e hs hy H y).center hc (hu.map _) hw ha
    (flow_zero H i k b y) (fun t j hj _ => after_unit e hs H k y t j hj)
  have hp : (SlideRaw.token s:ℝ) + AnchorRaw.basic s ≤ 2*(PremiumRaw.token s:ℝ) := by
    exact_mod_cast PremiumRaw.pair s (by omega)
  unfold AnchorRaw.S at hh
  push_cast at hh
  linarith only [hh,hp]

theorem earlier {d s : ℕ} (hd : d ≤ s) (hs : s ≤ 800) :
    PremiumRaw.token s ≤ PremiumRaw.token d := by
  induction s,hd using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact (PremiumRaw.mono s (by omega)).trans (ih (by omega))

theorem column_short (hc : ArcCover) (hr : r < 46)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) (hx : IsUnit x) (i : ℕ) (k : Fin 8) :
    ‖column (616+stop (r+1)) a x i k‖ ≤
    (PremiumRaw.token (PremiumRaw.start r+1-i):ℝ)/10^10 := by
  have ht : r < steps := by unfold steps; omega
  obtain ⟨_,_,hu,_,hstop,_⟩ := schedule.2.2 r ht
  obtain ⟨he,hv,_,_,hl⟩ := early_grid r hr
  have hw := hl k
  rw [he]
  rcases le_or_gt a i with hi|hi
  · rw [show mesh r+1-i = 0 by omega,PremiumRaw.first]
    have one : ((10^10:ℕ):ℝ)/10^10 = 1 := by norm_num
    rw [one]
    unfold column lastLaw
    exact end_bound (616+stop (r+1)) i k (Q:=1560-i) (by omega) _
  have hm := (first_range k).1
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (earlier (by omega : mesh r+1-i ≤ a-i) (by omega))) (by positivity))
  exact bound_early hc (by omega : a-i+(1560-a) = 1560-i) (i:=i) (by omega)
    (k:=k) (by omega) (H:=616+stop (r+1)) (by omega) (by omega)
    (hx.map (residueReduction (Nat.sub_le 1560 i)))

theorem wave_short (hc : ArcCover) (hr : r < 46)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) {ξ : ResidueGroup a} (hx : IsUnit ξ) (i : ℕ) :
    ‖wave (616+stop (r+1)) ξ i‖ ≤
    (PremiumRaw.token (PremiumRaw.start r+1-i):ℝ)/10^10 := by
  have ht : r < steps := by unfold steps; omega
  obtain ⟨y,hy,e⟩ := move_unit (by omega : 0<a)
    (hb.trans (schedule.2.2 r ht).2.2.1) hx (616+stop (r+1))
  rw [congrFun e i]
  unfold Hulls.joint
  rw [norm_mul,show ‖(1/8:ℂ)‖ = (1/8:ℝ) by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun k _ =>
    column_short hc hr ha hb hy i k)) (by norm_num : 0 ≤ (1/8:ℝ))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

#print axioms early_grid
#print axioms after_unit
#print axioms bound_early
#print axioms wave_short
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Premium
end
