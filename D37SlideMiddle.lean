module
public import D37SlideGrid
public import D37SlideFlow
public import D37SlidePay

/-! The price is uniform over the whole primitive unit group of each
conductor. This argument does not average the frequency. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Narrow.Slide
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 3400000
set_option exponentiation.threshold 6000

variable {r a : ℕ} {x : Z}

theorem column_middle (hc : ArcCover) (hl : 46 ≤ r) (hr : r < 62)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) (hx : IsUnit x) (i : ℕ) (k : Fin 8) :
    ‖column (616+stop (r+1)) a x i k‖ ≤
    (SlideRaw.token (min (mesh r+1-i) (SlideRaw.depth r k.val)):ℝ)/10^10 := by
  have ht : r < steps := by unfold steps; omega
  obtain ⟨_,_,hu,_,hstop,_⟩ := schedule.2.2 r ht
  obtain ⟨hv,hw⟩ := grid_width r hr hl k
  rcases le_or_gt a i with hi|hi
  · have z : mesh r+1-i = 0 := by omega
    rw [z,Nat.zero_min,show SlideRaw.token 0 = 10^10 by decide +kernel]
    have one : ((10^10:ℕ):ℝ)/10^10 = 1 := by norm_num
    rw [one]
    unfold column lastLaw
    exact end_bound (616+stop (r+1)) i k (Q:=1560-i) (by omega) _
  have hm := (first_range k).1
  refine le_trans ?_ (scalar (by omega : mesh r+1-i ≤ a-i) hw.1)
  exact piece_end_small hc hw (by omega : a-i+(1560-a) = 1560-i) (i:=i) (by omega)
    (k:=k) (by unfold reserve;omega) (H:=616+stop (r+1)) (by omega)
    (hx.map (residueReduction (Nat.sub_le 1560 i)))

theorem joint_middle (hc : ArcCover) (hl : 46 ≤ r) (hr : r < 62)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) (hx : IsUnit x) (i : ℕ) :
    ‖joint (616+stop (r+1)) a x i‖ ≤
    (SlideRaw.total r (mesh r+1-i):ℝ)/(8*10^10) := by
  unfold joint
  rw [norm_mul,show ‖(1/8:ℂ)‖ = (1/8:ℝ) by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun k _ =>
    column_middle hc hl hr ha hb hx i k)) (by norm_num : 0 ≤ (1/8:ℝ))).trans ?_
  rw [← sum_div,tokens_eq]
  exact le_of_eq (by ring)

theorem pay_complex (row : NoiseRaw.Row) (m : ℕ)
    (ht : SlideRaw.tally m r row 1392 ≤ 10^9)
    (hu : 0 < heightAt (r+1)) (hc : heightAt (r+1) ≤ (SlideRaw.ceiling r:ℝ)/1000)
    (f : ℕ → ℂ) (he : ∀ i, ‖f i‖ ≤ (SlideRaw.total r (m+1-i):ℝ)/(8*10^10)) :
    Dual (range 1392) (diagonal (r+1) (line row)) (fun i => ‖f i‖) :=
  pay_band row m ht hu hc _ (fun i => norm_nonneg (f i)) he

def Within (r : ℕ) : Prop :=
  ∀ a, mesh r < a → a ≤ mesh (r+1) → ∀ y : Z, IsUnit y →
  ∀ i : ℕ, ‖joint (616+stop (r+1)) a y i‖ ≤ (SlideRaw.total r (mesh r+1-i):ℝ)/(8*10^10)

theorem within_middle (hc : ArcCover) (hl : 46 ≤ r) (hr : r < 62) : Within r := by
  intro a ha hb y hy i
  exact joint_middle hc hl hr ha hb hy i

theorem within_paid (hs : r < steps) (hh : Within r) (row : NoiseRaw.Row)
    (hp : SlideRaw.tally (mesh r) r row 1392 ≤ 10^9)
    (hu : 0 < heightAt (r+1)) (ht : heightAt (r+1) ≤ (SlideRaw.ceiling r:ℝ)/1000) :
    UnitTest r (line row) := by
  intro a ha hb ξ hξ
  refine pay_complex row (mesh r) hp hu ht (wave (616+stop (r+1)) ξ) ?_
  intro i
  obtain ⟨y,hy,e⟩ := move_unit (by omega : 0<a)
    (hb.trans (schedule.2.2 r hs).2.2.1) hξ (616+stop (r+1))
  rw [congrFun e i]
  exact hh a ha hb y hy i

theorem middle_band (hc : ArcCover) (hl : 46 ≤ r) (hr : r < 62)
    (xs : List NoiseRaw.Row) (hp : SlideRaw.Test xs r) :
    UnitTest r (line (NoiseRaw.recordAt xs r)) := by
  obtain ⟨hu,ht⟩ := grid_height hl hr
  unfold SlideRaw.Test at hp
  rw [(grid_raw r hr hl).1] at hp
  have hs : r < steps := by unfold steps;omega
  exact within_paid hs (within_middle hc hl hr) _ hp hu ht

#print axioms column_middle
#print axioms joint_middle
#print axioms middle_band
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
