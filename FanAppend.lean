module
public import FanAffix

/-! Reinterpret the forecast words as physically valid inverse words. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Fresh
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 600000
open _root_.CollatzLocal.TritCube.Path
open _root_.CollatzLocal.TritCube.Path.Fan

variable {x m l t k z u f P K M U L : ℕ} {B : Finset ℕ} {goal : ℕ → Prop}

theorem append_group (hx : 0 < x) (S : Finset BWord) (hs : Free S)
    (ho : Afford goal B m P K M U L)
    (hp : ∀ w ∈ S, Fits (admissible B m) x k m u z w)
    (hw : 1 ≤ (2:ℚ)^f * ∑ w ∈ S, bwt w) :
    Coded goal x (P+f) (K+k) (M+m) (U+u) (L+z) := by
  have ht : ∀ w, ∃ T : Finset BWord, w ∈ S →
      1 ≤ (2:ℚ)^P * ∑ v ∈ T, bwt v ∧ Free T ∧
      ∀ v ∈ T, Fits goal x (K+k) (M+m) (U+u) (L+z) (w ++ v) := by
    intro w
    by_cases ha : w ∈ S
    · have hh := hp w ha
      obtain ⟨hb,hu,hpos⟩ := hh.2.1
      obtain ⟨T,hT,hf,hW⟩ := ho _ hb hu hpos
      exact ⟨T,fun _ => ⟨hT,hf,fun v hv => fits_append hx hh (hW v hv)⟩⟩
    exact ⟨∅,fun h => (ha h).elim⟩
  let T := fun w => (ht w).choose
  have hh := fun w ha => (ht w).choose_spec ha
  let j := fun _ : BWord => (0:ℕ)
  refine ⟨(S.sigma T).image (long [] j),?_,concat [] j hs (fun w ha => (hh w ha).2.1),?_⟩
  · rw [sum_image (free_inj [] j hs),sum_sigma,pow_add,mul_comm (2^P:ℚ),mul_assoc,
      mul_sum]
    refine hw.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
    intro w ha
    have he : (∑ v ∈ T w, bwt (long [] j ⟨w,v⟩)) =
        bwt w * ∑ v ∈ T w, bwt v := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ => bwt_append w v
    rw [he,mul_left_comm]
    exact le_mul_of_one_le_right (bwt_pos w).le (hh w ha).1
  · intro a ha
    obtain ⟨⟨w,v⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hw,hv⟩ := mem_sigma.mp h
    exact (hh w hw).2.2 v hv

theorem extend (ho : Afford goal B m P K M U L)
    (lo : 2^t ≤ 2^u * 3^m) (hi : 3^(m+k) ≤ 2^(t+z)) :
    Afford goal (_root_.CollatzLocal.TritCube.Path.Fan.failed l t m k f B)
      l (P+f) (K+k) (M+m) (U+u) (L+z) := by
  intro x he hu hx
  have hu' : x%3 ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
  have hg : 1/2^f < _root_.CollatzLocal.TritCube.Path.Fan.gain x t m k B := by
    by_contra! hn
    exact he (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),x,hu',rfl,hn⟩)
  exact append_group hx (offer x m t k B) group_free ho
    (fun _ hw => pay_scale hw hu' lo hi) (offer_pay hg.le)

theorem proportion (m : ℕ) (B : Finset ℕ) :
    (fraction m B : ℝ) = _root_.CollatzLocal.TritCube.Path.Fan.density m B := by
  rw [fraction,_root_.CollatzLocal.TritCube.Path.Fan.density]
  push_cast
  ring

#print axioms append_group
#print axioms extend
#print axioms proportion
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Fresh
end
