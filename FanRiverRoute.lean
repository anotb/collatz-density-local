module
public import FanRiverCore
public import FanRiverGather

/-! The path census with its four finite certificates separated. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.PowerLift
open Finset Port

theorem river_of (ev : River.Evidence) (s : River.Warm) (z : River.Small)
    (w : Source.Duration.Profile) (l B h R : ℕ) (bad : Finset ℕ)
    (hb : 23000 ≤ B) (hu : B ≤ 34000) (hh : h+21 ≤ B) (hp : 7*B ≤ 100*h)
    (hr : 9*B ≤ 2*R) (hm : 3^l ≤ 2^B)
    (hd : Stage.fraction l bad ≤ 1/2^(h+4)) :
    ∃ S : Finset ℕ, SameAge S ∧ 5 ≤ 6*(2:ℚ)^(h+21)*mass S ∧
      ∀ x ∈ S, 2^(B-2) ≤ x ∧ x < 2^(B+2) ∧ Odd x ∧ x%3 ≠ 0 ∧
        x%3^l ∉ bad ∧ ∃ i ≤ R, collatzAccel^[i] x = 1 := by
  let R₀ := (9*B+1)/2
  have hr₀ : 9*B ≤ 2*R₀ := by unfold R₀;omega
  have hs₀ : R₀ ≤ R := by unfold R₀;omega
  have ht₀ : R₀ < 2^18 := by unfold R₀;omega
  obtain ⟨A,hc,ha⟩ := River.source ev s z w hb hu (by omega) hp hr₀
  obtain ⟨S,he,hw,hs⟩ := river_gather_from hh ht₀ hm hd hc ha
  refine ⟨S,he,hw,?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅,i,hi,hc⟩ := hs x hx
  exact ⟨h₁,h₂,h₃,h₄,h₅,i,hi.trans hs₀,hc⟩

#print axioms river_of
end CollatzLocal.Narrow.DensityRoute.PowerLift
end
