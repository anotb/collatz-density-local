module
public import FanRiverRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Explicit shorter calendars. The three price tests clear all real
denominators with 1,600,000 × 127. They use natural subtraction only
for the chosen cardinality exponent B-h. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.PowerLift
open Finset Port

set_option maxHeartbeats 1600000

theorem river_short_of (ev : River.Evidence) (s : River.Warm) (z : River.Small)
    (w : Source.Duration.Profile) (l B h R : ℕ) (bad : Finset ℕ) (T M X W F : ℕ)
    (hb : 5 ≤ B) (hh : h+21 ≤ B) (hu : R < 2^18)
    (hm : 3^l ≤ 2^B) (hd : Stage.fraction l bad ≤ 1/2^(h+4))
    (ht : T=B-2) (hT : 500≤T) (hX : 40≤X) (hXT : X<T)
    (hW : 241*(T-X+6) ≤ 100*W) (hr : 2530+M+W≤R)
    (hF : F≤100000) (he : 100*F+20000≤89*T)
    (hx : 203200000*20+15036800*X ≤ 1603121*M)
    (hw : 203200000*(B-h+25) ≤ 184000000*T+1603121*M+4163200*X)
    (hf : 203200000*(B-h+20) ≤ 188163200*T+1603121*F) :
    ∃ S : Finset ℕ, SameAge S ∧ 5 ≤ 6*(2:ℚ)^(h+21)*mass S ∧
      ∀ x ∈ S, 2^(B-2) ≤ x ∧ x < 2^(B+2) ∧ Odd x ∧ x%3 ≠ 0 ∧
        x%3^l ∉ bad ∧ ∃ i ≤ R, collatzAccel^[i] x = 1 := by
  obtain ⟨U,hc,htotal⟩ := ev
  obtain ⟨k,p,hl⟩ := River.law_of_profile hc htotal
  have count : 2^(B-h) ≤ (River.stock T R).card := by
    apply River.harvested hl s z w hT hX hXT hW hr hF he
    · have h₁ : (203200000:ℝ)*20+15036800*X ≤ 1603121*M := by exact_mod_cast hx
      unfold River.deficit River.speed
      linarith only [h₁]
    · have h₂ : 203200000*(((B-h:ℕ):ℝ)+25) ≤
          184000000*T+1603121*M+4163200*X := by exact_mod_cast hw
      unfold River.exponent River.speed
      linarith only [h₂]
    · have h₃ : 203200000*(((B-h:ℕ):ℝ)+20) ≤
          188163200*T+1603121*F := by exact_mod_cast hf
      unfold River.exponent River.speed
      linarith only [h₃]
  apply river_gather_from hh hu hm hd count
  intro x hmem
  have hB : B-2+2=B := Nat.sub_add_cancel ((by decide : 2 ≤ 5).trans hb)
  rw [← ht,show B+2=T+4 by omega]
  exact River.stock_good hmem

#print axioms river_short_of
end CollatzLocal.Narrow.DensityRoute.PowerLift
end
