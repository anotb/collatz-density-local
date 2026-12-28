module
public import D37PoolCost
public import D37PoolWindow
public import D37PoolColumn
public import D37PoolClip
public import D37PoolTerms

/-! The counts in each band meet at one common number of odd steps. The quoted cost covers time before and after the cut. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Five _root_.CollatzLocal.Narrow.Slide
open _root_.CollatzLocal.PoolRaw
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000


theorem rate_of {r d : ℕ} (h : Good r) (hl : 11≤d) (hu : d≤71) : Rate r d := by
  have hi := h.2 (d-11) (by omega)
  rwa [Nat.sub_add_cancel hl] at hi

theorem quotes (bank : ∀ r < 20, Good r) : Quotes := by
  intro r a i x hc hr ha hb hx hi
  have hr' : r<46 := by omega
  obtain ⟨_,hd,_,hs⟩ := Twice.depth hr' ha hb hi
  obtain ⟨_,hl,hu⟩ := Twice.slot_bounds hr' hi
  obtain ⟨F,hf,he,ht⟩ := column hr ha hb hx hi
  have hx' : IsUnit (x.val : ResidueGroup (a-i)) := by
    have hsmall : a-i ≤ 1560 := by omega
    rw [← residueReduction_natCast hsmall,ZMod.natCast_zmod_val]
    exact hx.map _
  have hj : a-i+62 ≤ depth r i := by
    have h1 := (Premium.early_grid _ hr').1
    have h2 := (by decide +kernel : ∀ r<20, mesh (r+1)=mesh r+10) _ hr
    unfold depth
    omega
  let d := PremiumRaw.start r+1-i
  let c := PoolRaw.center r d
  let b := PoolRaw.radius r d
  let err (t : ℕ) := (excess c b (PoolRaw.read (PoolRaw.word r) t):ℝ)/C
  have hrow := bank _ hr
  obtain ⟨hcc,hbb,h1,h2⟩ := rate_of hrow hl hu
  have hce : (c:ℝ)/C ≤ 1 := (div_le_one cpos).mpr (Nat.cast_le.mpr hcc)
  have hbe : (0:ℝ)<(b:ℝ)/C := div_pos (Nat.cast_pos.mpr hbb) cpos
  have hc' : (0:ℝ)≤(c:ℝ)/C := div_nonneg (Nat.cast_nonneg _) cpos.le
  have ho : ∀ t<400, ‖F (t+1) (depth r i) - (((c:ℝ)/C:ℝ):ℂ)‖ ≤ (b:ℝ)/C + err t := by
    intro t hn
    rw [ht t hn]
    unfold err
    rw [hrow.1]
    exact margin c b (clock_bounds hr hn).1 (clock_bounds hr hn).2
  have hh := clipping (err:=err) hc hx' hd hs hj hc' hce hbe hf
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) cpos.le) ho
  rw [he] at hh
  have hp : 0 ≤ Twice.part x a r i := div_nonneg (norm_nonneg _) (Ramp.positive _).le
  have eq : (Twice.part x a r i) * Ramp.price d = Twice.amp x a i :=
    div_mul_cancel₀ _ (Ramp.positive d).ne'
  have hh' := mul_le_mul_of_nonneg_left (Twice.price_le (show d≤80 by unfold d;omega)) hp
  rw [eq] at hh'
  have hm : d+70<400 := by unfold d;omega
  have bound : stopped (depth r i) err ≤ (payment (d+70) c b (PoolRaw.word r):ℝ)/(L*(C:ℝ)) :=
    pay hm c b (PoolRaw.word r)
  exact combine h1 h2 hp hh' (hh.trans (add_le_add le_rfl bound))

#print axioms quotes
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
