module
public import D37PremiumBudget
public import D37SlackRamp
public import D37TwiceRaw

/-!
# Signed clock estimate with a shared frequency

Keep the norm of the time-independent term in the signed comparison.
All eight windows have the same starting rotation. Taking a smaller
conductor is reduction of this one rotation for every head count.
-/
@[expose] public section
namespace CollatzLocal.Narrow.Slide
open Finset CollatzPosDens Five.Marked
noncomputable section

theorem Frame.keep {s l H : ℕ} {x : ResidueGroup s} {F : ℕ → ℕ → ℂ}
    (h : Frame x l H F) (hc : ArcCover) (hx : IsUnit x)
    (hw : Width 176 l) (hs : s ≤ 80)
    (hz : ∀ t, H < t → ∀ j, F t j = 0)
    (hc' : ∀ t j, s ≤ j → j ≤ s+l → ‖2*F t j-1‖ ≤ 1) :
    2*‖F 0 0‖ ≤ (SlideRaw.token s:ℝ)/10^10 + ‖refLawDft s x‖ := by
  have hs' := h.sign hc hx hz hc'
  have he : ‖signedFrame x F 0 0‖ ≤ (SlideRaw.token s:ℝ)/10^10 := by
    have hmin : s ≤ 176 := by omega
    have hk := scalar (le_refl s) hmin
    rw [min_self] at hk
    exact (le_min (hs'.bound _ _ (by omega)) (hs'.rich hc hw hx 0)).trans hk
  have ho : future 1 x 0 0 = refLawDft s x := by
    rw [future_first,clock,← dft_one]
    simp
  have heq : 2*F 0 0 = signedFrame x F 0 0 + refLawDft s x := by
    rw [signedFrame,ho,sub_add_cancel]
  rw [← Complex.norm_ofNat (n:=2), ← norm_mul,heq]
  exact (norm_add_le ..).trans (add_le_add he le_rfl)

end
end CollatzLocal.Narrow.Slide

namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Twice
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Narrow.Slide Hulls NoiseRaw
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 35000

variable {r a i : ℕ} {x : Z}

def slots (r : ℕ) : Finset ℕ := (range 61).image (TwiceRaw.idx r)

theorem idx_inj (r : ℕ) : Set.InjOn (TwiceRaw.idx r) (range 61 : Finset ℕ) := by
  intro i _ j _ he
  unfold TwiceRaw.idx at he
  omega

theorem slot_bounds (hr : r < 46) (hi : i ∈ slots r) :
    i < 1392 ∧ 11 ≤ PremiumRaw.start r + 1 - i ∧ PremiumRaw.start r + 1 - i ≤ 71 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [mem_range] at hj
  unfold TwiceRaw.idx PremiumRaw.start
  omega

theorem covers (hr : r < 46) : slots r ⊆ range 1392 := fun _ hi =>
  mem_range.mpr (slot_bounds hr hi).1

theorem depth (hr : r < 46) (ha : mesh r < a) (hb : a ≤ mesh (r+1))
    (hi : i ∈ slots r) : i ≤ a ∧ PremiumRaw.start r + 1 - i ≤ a-i ∧ 11 ≤ a-i ∧ a-i ≤ 80 := by
  have ht := (Premium.early_grid _ hr).1
  have hu := (by decide +kernel : ∀ j < 46, mesh (j+1) = mesh j + 10) r hr
  obtain ⟨_,h₁,h₂⟩ := slot_bounds hr hi
  omega

def amp (x : Z) (a i : ℕ) : ℝ := ‖refLawDft (a-i) (x.val : ResidueGroup (a-i))‖
def part (x : Z) (a r i : ℕ) : ℝ := amp x a i / Ramp.price (PremiumRaw.start r+1-i)

theorem shared {Q : ℝ} (h : Ramp.Weighted Q) (hr : r < 46)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) (hx : IsUnit x) :
    (∑ i ∈ slots r, part x a r i ^ 2) ≤ Q := by
  have hx' := isResidueUnit_iff.mp ((isResidueUnit_iff_isUnit (by decide : 0 < 1560) x).mpr hx)
  have hij : Set.InjOn (fun i => a-i) (slots r) := by
    intro i hi j hj he
    have := (depth hr ha hb hi).1
    have := (depth hr ha hb hj).1
    dsimp only at he
    omega
  have hs : (slots r).image (fun i => a-i) ⊆ Icc 11 80 := by
    intro s h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact mem_Icc.mpr (depth hr ha hb hi).2.2
  refine le_trans ?_ (h.extend x.val hx')
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun s => Ramp.weight s * Variation.Joint.cost x.val s) hs
    (fun _ _ _ => mul_nonneg (by unfold Ramp.weight; positivity) (sq_nonneg _)))
  rw [sum_image hij]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,hl,h₁,h₂⟩ := depth hr ha hb hi
  exact Ramp.consume h₁ h₂ hl x.val

theorem price_le {d : ℕ} (hd : d ≤ 80) : Ramp.price d ≤ (TwiceRaw.coeff d:ℝ)/10^10 := by
  have ht := (by decide +kernel : ∀ j ≤ 80,
    Ramp.feeSq j * (10^10)^2 ≤ (TwiceRaw.coeff j)^2 * 2^128) _ hd
  have hu : (Ramp.feeSq d:ℝ) * (10^10)^2 ≤ (TwiceRaw.coeff d:ℝ)^2 * 2^128 := by
    exact_mod_cast ht
  rw [Ramp.price,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact hu

theorem steep_le {s d : ℕ} (hl : d ≤ s) (hu : s ≤ 80) : SlideRaw.token s ≤ SlideRaw.token d := by
  induction s,hl using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact (TwiceRaw.slide_mono _ (by omega)).trans (ih (by omega))

theorem one_window {s b Q H : ℕ} {k : Fin 8}
    (hc : ArcCover) (e : s+b = Q) (hs : 1560 ≤ i+Q)
    (hy : i+s+120 ≤ (Calendar.first k).low) (ht : H ≤ (Calendar.first k).date)
    (ha : s ≤ 80) {y : ResidueGroup Q} (hu : IsUnit y) :
    2 * ‖pieceEnd H i k Q (3^b*y)‖ ≤ (SlideRaw.token s:ℝ)/10^10 +
      ‖refLawDft s (residueReduction (by omega : s ≤ Q) y)‖ := by
  rw [← start_flow _ _ _ _ _ ht]
  have hw : Width 176 120 := by unfold Width; decide +kernel
  exact (flow_frame e hs hy H y).keep hc (hu.map _) hw ha (flow_zero H i k b y)
    (fun t j hj _ => Premium.after_unit e hs H k y t j hj)

theorem slot_column (hc : ArcCover) (hr : r < 46)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) (hx : IsUnit x)
    (hi : i ∈ slots r) (k : Fin 8) :
    2*‖column (616+stop (r+1)) a x i k‖ ≤
    (SlideRaw.token (PremiumRaw.start r + 1 - i):ℝ)/10^10 + amp x a i := by
  have ht : r < steps := by unfold steps; omega
  obtain ⟨_,_,hu,_,hstop,_⟩ := schedule.2.2 r ht
  obtain ⟨_,hv,_,_,hl⟩ := Premium.early_grid r hr
  have hw := hl k
  obtain ⟨hi',h₁,_,h₂⟩ := depth hr ha hb hi
  have hm := (first_range k).1
  have h := one_window hc (by omega : a-i+(1560-a) = 1560-i) (i:=i) (by omega)
    (k:=k) (by omega) (H:=616+stop (r+1)) (by omega) h₂
    (hx.map (residueReduction (Nat.sub_le 1560 i)))
  rw [residueReduction_residueReduction] at h
  have eq : residueReduction (by omega : a-i ≤ 1560) x = (x.val : ResidueGroup (a-i)) := by
    rw [← ZMod.natCast_zmod_val x,residueReduction_natCast,ZMod.natCast_zmod_val]
  rw [eq] at h
  exact h.trans (add_le_add (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (steep_le h₁ h₂)) (by positivity)) le_rfl)

private theorem combine (f : Fin 8 → ℂ) {w u p v : ℝ}
    (h : ∀ k, 2 * ‖f k‖ ≤ w/10^10 + u) (hv : u ≤ p * (v/10^10)) :
    2*10^10*‖(1/8:ℂ)*∑ k, f k‖ ≤ w + v*p := by
  have hw := sum_le_sum (s:=univ) fun k _ => h k
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hw
  rw [norm_mul,show ‖(1/8:ℂ)‖ = (1/8:ℝ) by norm_num]
  have hn := norm_sum_le (univ : Finset (Fin 8)) f
  linarith only [hv, hw, hn]

attribute [local irreducible] Hulls.column SlideRaw.token TwiceRaw.coeff
set_option maxRecDepth 46000 in
theorem slot_joint (hc : ArcCover) (hr : r < 46)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) (hx : IsUnit x) (hi : i ∈ slots r) :
    2*10^10*‖Hulls.joint (616+stop (r+1)) a x i‖ ≤
    SlideRaw.token (PremiumRaw.start r + 1 - i) +
      (TwiceRaw.coeff (PremiumRaw.start r + 1 - i):ℝ) * part x a r i := by
  let d := PremiumRaw.start r + 1 - i
  have hd : d ≤ 80 := (slot_bounds hr hi).2.2.trans (by decide)
  have hp : 0 ≤ part x a r i := div_nonneg (norm_nonneg _) (Ramp.positive _).le
  have he : (part x a r i) * Ramp.price d = amp x a i :=
    div_mul_cancel₀ _ (Ramp.positive d).ne'
  have hv := mul_le_mul_of_nonneg_left (price_le hd) hp
  rw [he] at hv
  have hs := slot_column (r:=r) (a:=a) (x:=x) (i:=i) hc hr ha hb hx hi
  have h := combine (w:=(SlideRaw.token (PremiumRaw.start r + 1 - i):ℝ)) (p:=part x a r i)
    (u:=amp x a i) (v:=(TwiceRaw.coeff d:ℝ))
    (fun k => Hulls.column (616+stop (r+1)) a x i k)
    hs hv
  unfold Hulls.joint
  exact h

#print axioms Frame.keep
#print axioms shared
#print axioms slot_column
#print axioms slot_joint
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Twice
end
