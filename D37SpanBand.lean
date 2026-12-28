module
public import D37SlideMiddle
public import D37SpanFlow
public import D37SpanSums

/-! Count and price the last three bands before the terminal region. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Narrow.Slide
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 6500

variable {r a : ℕ} {x : Z}

theorem span_grid : ∀ r < 65, 62 ≤ r → SlideRaw.later r = mesh r ∧
    mesh (r+1) ≤ 1233 ∧ 0 < bound (r+1) ∧
    1000*(3*2^65*3^(mesh (r+1)))*bound (r+1) ≤ SlideRaw.ceiling r * 2^(616+stop (r+1)) ∧
    ∀ k : Fin 8, SlideRaw.depth r k.val = 176 ∧ 1253 ≤ (Calendar.first k).low := by
  decide +kernel

theorem column_extra (hc : ArcCover) (hl : 62 ≤ r) (hr : r < 65)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) (hx : IsUnit x) (i : ℕ) (k : Fin 8) :
    ‖column (616+stop (r+1)) a x i k‖ ≤
    (SlideRaw.token (min (mesh r+1-i) (SlideRaw.depth r k.val)):ℝ)/10^10 := by
  have ht : r < steps := by unfold steps; omega
  obtain ⟨_,_,hu,_,hstop,_⟩ := schedule.2.2 r ht
  obtain ⟨_,hv,_,_,he⟩ := span_grid r hr hl
  obtain ⟨hkey,hw⟩ := he k
  rw [hkey]
  rcases le_or_gt a i with hi|hi
  · have z : mesh r+1-i = 0 := by omega
    rw [z,Nat.zero_min,show SlideRaw.token 0 = 10^10 by decide +kernel]
    have one : ((10^10:ℕ):ℝ)/10^10 = 1 := by norm_num
    rw [one]
    unfold column lastLaw
    exact end_bound (616+stop (r+1)) i k (Q:=1560-i) (by omega) _
  have hm := (first_range k).1
  refine le_trans ?_ (scalar (by omega : mesh r+1-i ≤ a-i) (le_refl 176))
  exact piece_end_short hc (by omega : a-i+(1560-a) = 1560-i) (i:=i) (by omega)
    (by omega) (k:=k) (by omega) (H:=616+stop (r+1)) (by omega)
    (hx.map (residueReduction (Nat.sub_le 1560 i)))

theorem within_extra (hc : ArcCover) (hl : 62 ≤ r) (hr : r < 65) : Within r := by
  intro a ha hb y hy i
  unfold joint
  rw [norm_mul,show ‖(1/8:ℂ)‖ = (1/8:ℝ) by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun k _ =>
    column_extra hc hl hr ha hb hy i k)) (by norm_num : 0 ≤ (1/8:ℝ))).trans ?_
  rw [← sum_div,tokens_eq]
  exact le_of_eq (by ring)

theorem extra_band (hc : ArcCover) (hl : 62 ≤ r) (hr : r < 65)
    {xs : List NoiseRaw.Row} (hp : SlideRaw.Three xs) :
    UnitTest r (line (NoiseRaw.recordAt xs r)) := by
  obtain ⟨he,_,hb,ht,_⟩ := span_grid r hr hl
  have hh := hp r hl hr
  rw [he] at hh
  refine within_paid (by unfold steps;omega) (within_extra hc hl hr) _ hh ?_ ?_
  · unfold heightAt rate
    positivity
  unfold heightAt rate
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num),
    mul_comm _ (1000:ℝ),← mul_assoc]
  exact_mod_cast ht

#print axioms column_extra
#print axioms within_extra
#print axioms extra_band
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
