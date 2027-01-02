module
public import FanCover
public import D37DeltaPathPrice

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

variable {x m l t k u f : ℕ} {B : Finset ℕ}

theorem step_phys (x : ℕ) (e : Bool) (h : legal x e) :
    bstep e x = (move x e : ℚ) := by
  cases e with
  | false => simp [move,bstep]
  | true =>
    have h' : 3 * move x true + 1 = 2*x := by simp [move,legal] at *; omega
    have hr : (3:ℚ) * move x true + 1 = 2*x := by exact_mod_cast h'
    change (2*(x:ℚ)-1)/3 = _
    linarith only [hr]

theorem source_phys {w : BWord} (h : good x w) : bsrc w x = (_root_.CollatzLocal.TritCube.Path.walk x w : ℚ) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    change bsrc w (bstep e x) = _
    rw [step_phys _ _ h.1]
    exact ih h.2

theorem ones_eq (w : BWord) :
    ones w = _root_.CollatzLocal.TritCube.Path.rank w := by
  induction w with
  | nil => simp [ones,_root_.CollatzLocal.TritCube.Path.rank]
  | cons e w ih =>
    cases e <;> simp [ones,_root_.CollatzLocal.TritCube.Path.rank,bit] at *
    all_goals omega

def offer (x m t k : ℕ) (B : Finset ℕ) :=
  (words t).filter (keep x m k B)

theorem group_free : Free (offer x m t k B) := by
  intro a ha b hb h
  have he := (mem_words _ _).mp (mem_filter.mp ha).1
  have hf := (mem_words _ _).mp (mem_filter.mp hb).1
  obtain ⟨v,hv⟩ := h
  rw [← hv,List.length_append] at hf
  have hv' : v = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [hv'] using hv

theorem offer_pay (hg : 1/2^f ≤ _root_.CollatzLocal.TritCube.Path.Fan.gain x t m k B) :
    1 ≤ (2:ℚ)^f * ∑ w ∈ offer x m t k B, bwt w := by
  have hE : _root_.CollatzLocal.TritCube.Path.Fan.gain x t m k B = ((∑ w ∈ offer x m t k B, bwt w : ℚ) : ℝ) := by
    rw [_root_.CollatzLocal.TritCube.Path.Fan.gain,Rat.cast_sum]
    refine sum_congr rfl fun w hw => ?_
    have h := (mem_words _ _).mp (mem_filter.mp hw).1
    rw [bwt,ones_eq,h, _root_.CollatzLocal.TritCube.Path.Fan.weight]
    push_cast
    rfl
  rw [hE,div_le_iff₀ (by positivity),mul_comm] at hg
  exact_mod_cast hg

theorem pay_scale {w : BWord}
    (h : w ∈ offer x m t k B) (hu : x%3 ≠ 0)
    (lo : 2^t ≤ 2^u * 3^m) (hi : 3^(m+k) ≤ 2^(t+l)) :
    Fits (admissible B m) x k m u l w := by
  obtain ⟨hw,hg,hk,hb⟩ := mem_filter.mp h
  have hlen := (mem_words _ _).mp hw
  have hr : ones w ≤ k := by rw [ones_eq]; exact hk
  have hv : BValid (x:ℚ) w := by simp [BValid, source_phys hg]
  refine ⟨hv,?_,hr,?_,?_⟩
  · have hs : clockSrc x w = _root_.CollatzLocal.TritCube.Path.walk x w := by simp [clockSrc,source_phys hg]
    rw [hs]
    have hunit := walk_unit hu hg
    exact ⟨hb,fun h' => hunit (Nat.mod_eq_zero_of_dvd h'),by omega⟩
  · rw [bwt,hlen,← mul_div_assoc,one_le_div (by positivity)]
    have hq : (2:ℚ)^t ≤ 2^u * 3^m := by exact_mod_cast lo
    exact hq.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  · rw [bwt,hlen,← mul_div_assoc,div_le_iff₀ (by positivity),← pow_add,← pow_add,Nat.add_comm l]
    have h' : 3^(m+ones w) ≤ 3^(m+k) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hr m)
    exact_mod_cast h'.trans hi

#print axioms source_phys
#print axioms offer_pay
#print axioms pay_scale
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Fresh
end
