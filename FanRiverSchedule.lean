module
public import FanRiverFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A single integer calendar for the whole input range. The two
terminal prices share the same height and odd deadline. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River
open Source Source.Contact
set_option maxHeartbeats 1600000

theorem calendar {B h R : ℕ} (hb : 23000 ≤ B) (hu : B ≤ 34000)
    (hp : 7*B ≤ 100*h) (hr : 9*B ≤ 2*R) :
    ∃ T M X W F : ℕ, T=B-2 ∧ 20000≤T ∧ 40≤X ∧ X<T ∧
      241*(T-X+6) ≤ 100*W ∧ 2530+M+W≤R ∧ F≤100000 ∧ 100*F+20000≤89*T ∧
      20+deficit*X ≤ speed*M ∧
      (B:ℝ)-h+25 ≤ (115/127)*T+speed*M+(exponent-115/127)*X ∧
      (B:ℝ)-h+20 ≤ exponent*T+speed*F := by
  let T := B-2
  let M := 261*B/100
  let X := 266*B/1000
  let W := (241*(T-X+6)+99)/100
  let F := 89*T/100-200
  have ht : T+2=B := by unfold T; omega
  have hm : 261*B ≤ 100*M+99 := by unfold M; omega
  have hm' : 100*M ≤ 261*B := by unfold M; omega
  have hx : 266*B ≤ 1000*X+999 := by unfold X; omega
  have hx' : 1000*X ≤ 266*B := by unfold X; omega
  have hw : 241*(T-X+6) ≤ 100*W := by unfold W; omega
  have hw' : 100*W ≤ 241*(T-X+6)+99 := by unfold W; omega
  have hf : 89*T ≤ 100*F+20099 := by unfold F; omega
  have hf' : 100*F+20000 ≤ 89*T := by unfold F; omega
  refine ⟨T,M,X,W,F,rfl,by omega,by omega,by omega,hw,by omega,by omega,hf',?_,?_,?_⟩
  · have h₁ : (23000:ℝ) ≤ B := by exact_mod_cast hb
    have h₂ : 261*(B:ℝ) ≤ 100*M+99 := by exact_mod_cast hm
    have h₃ : 1000*(X:ℝ) ≤ 266*B := by exact_mod_cast hx'
    unfold deficit speed
    linarith only [h₁,h₂,h₃]
  · have h₁ : (23000:ℝ) ≤ B := by exact_mod_cast hb
    have h₂ : 261*(B:ℝ) ≤ 100*M+99 := by exact_mod_cast hm
    have h₃ : 266*(B:ℝ) ≤ 1000*X+999 := by exact_mod_cast hx
    have h₄ : 7*(B:ℝ) ≤ 100*h := by exact_mod_cast hp
    have h₅ : (T:ℝ)+2 = B := by exact_mod_cast ht
    unfold exponent speed
    linarith only [h₁,h₂,h₃,h₄,h₅]
  · have h₁ : (23000:ℝ) ≤ B := by exact_mod_cast hb
    have h₂ : 89*(T:ℝ) ≤ 100*F+20099 := by exact_mod_cast hf
    have h₃ : 7*(B:ℝ) ≤ 100*h := by exact_mod_cast hp
    have h₄ : (T:ℝ)+2 = B := by exact_mod_cast ht
    unfold exponent speed
    linarith only [h₁,h₂,h₃,h₄]

#print axioms calendar
end CollatzLocal.Narrow.DensityRoute.Port.River
end
