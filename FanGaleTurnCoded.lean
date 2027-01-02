module
public import FanAppend
public import FanGaleTurnData

/-! Exactly two inverse odd operations. The length bounds give the two
opposite powers for the height calculation. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Fresh
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal.TritCube.Path.Fan.GaleTurn
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def pairWord (j : ℕ) : BWord :=
  doubles (a j) ++ [true] ++ doubles (b j) ++ [true] ++ doubles (c j)

theorem pair_marks (j : ℕ) : ones (pairWord j) = 2 := by
  simp only [pairWord,ones_append,doubles_marks]
  rfl

theorem pair_length (j : ℕ) : (pairWord j).length = span j := by
  simp only [pairWord,List.length_append,doubles,List.length_replicate,List.length_cons,
    List.length_nil,span]
  omega

theorem pair_weight (j : ℕ) : bwt (pairWord j) = 9/2^span j := by
  rw [bwt,pair_marks,pair_length]
  norm_num

theorem pair_price {j : ℕ} (hl : 13 ≤ span j) (ht : span j ≤ 36) :
    1 ≤ 2^33*bwt (pairWord j) ∧ 2^9*bwt (pairWord j) ≤ 1 := by
  rw [pair_weight,← mul_div_assoc,one_le_div (by positivity),
    ← mul_div_assoc,div_le_one (by positivity)]
  exact ⟨(pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ht).trans (by norm_num),
    le_trans (by norm_num : (2:ℚ)^9*9 ≤ 2^13)
      (pow_le_pow_right₀ (by norm_num) hl)⟩

theorem pair_source {x y j : ℕ}
    (he : _root_.CollatzLocal.TritCube.Path.Fan.GaleTurn.start j x =
      _root_.CollatzLocal.TritCube.Path.Fan.GaleTurn.offset j + 9*y) :
    bsrc (pairWord j) x = (y:ℚ) := by
  have hq : (2:ℚ)^(a j+b j+c j+2) * x =
      (2^(b j+c j+1)+3*2^c j) + 9*y := by
    unfold _root_.CollatzLocal.TritCube.Path.Fan.GaleTurn.start span
      _root_.CollatzLocal.TritCube.Path.Fan.GaleTurn.offset at he
    exact_mod_cast he
  simp only [pow_add] at hq
  simp only [pairWord,bsrc_append,doubles_src]
  change 2^c j * ((2*(2^b j*((2*(2^a j*(x:ℚ))-1)/3))-1)/3) = y
  linarith only [hq]

theorem galeCoded {goal : ℕ → Prop} {x y j P K M U V Z : ℕ}
    (hl : 13 ≤ span j) (ht : span j ≤ 36) (hx : 0 < x)
    (he : _root_.CollatzLocal.TritCube.Path.Fan.GaleTurn.start j x =
      _root_.CollatzLocal.TritCube.Path.Fan.GaleTurn.offset j + 9*y)
    (hc : Coded goal y P K M U V) (hz : V ≤ Z+9) :
    Coded goal x (P+33) (K+2) M (U+33) Z := by
  obtain ⟨W,hW,hf,hv⟩ := hc
  obtain ⟨hp,hq⟩ := pair_price hl ht
  have hs := pair_source he
  have hvalid (z : ℕ) : (z:ℚ).den = 1 := by simp
  have hnum (z : ℕ) : (z:ℚ).num.toNat = z := by simp
  have hh : Fits (fun _ => True) x 2 0 33 0 (pairWord j) := by
    refine ⟨by rw [BValid,hs];exact hvalid _,trivial,(pair_marks _).le,?_,?_⟩
    · rw [pow_zero,mul_one]
      exact hp
    · rw [pow_zero,one_mul,pow_zero]
      linarith only [hq]
  refine ⟨W.image (fun w => pairWord j ++ w),?_,?_,?_⟩
  · rw [sum_image (fun _ _ _ _ e => List.append_cancel_left e)]
    simp only [bwt_append,← mul_sum]
    rw [pow_add,mul_assoc,← mul_assoc (2^33:ℚ)]
    exact hW.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sum_nonneg fun w _ => (bwt_pos w).le) hp)
      (by positivity))
  · intro s hs' r hr h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs'
    obtain ⟨v,hw,rfl⟩ := mem_image.mp hr
    obtain ⟨t,ht'⟩ := h
    rw [List.append_assoc] at ht'
    have he' := hf u hu v hw ⟨t,List.append_cancel_left ht'⟩
    rw [he']
  · intro w hw
    obtain ⟨v,hmem,rfl⟩ := mem_image.mp hw
    have he' : clockSrc x (pairWord j) = y := by rw [clockSrc,hs];exact hnum _
    have hv' : Fits goal (clockSrc x (pairWord j)) K M U V v := by rw [he'];exact hv v hmem
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := fits_append hx hh hv'
    refine ⟨h₁,h₂,h₃,h₄,?_⟩
    rw [bwt_append]
    have hp' : 0 ≤ (3:ℚ)^M*bwt v := mul_nonneg (by positivity) (bwt_pos v).le
    have h₅ := hv'.2.2.2.2
    apply le_of_mul_le_mul_left _ (by positivity : 0<(2:ℚ)^9)
    calc
      _ = (2^9*bwt (pairWord j))*(3^M*bwt v) := by ring
      _ ≤ 3^M*bwt v := mul_le_of_le_one_left hp' hq
      _ ≤ 2^V := h₅
      _ ≤ 2^(Z+9) := pow_le_pow_right₀ (by norm_num) hz
      _ = _ := by rw [pow_add,mul_comm]

#print axioms galeCoded
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Fresh
end
