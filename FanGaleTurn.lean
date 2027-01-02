module
public import FanGaleTurnCover
public import FanGaleTurnCoded

/-! A two-odd prefix from any unit costs 33 upper bits.
Two additional trits keep the same exceptional-set loss of 162. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Fresh
open Finset
open _root_.CollatzLocal.TritCube.Path
open _root_.CollatzLocal.TritCube.Path.Fan
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

theorem galeRotateTight {m l t k u z F dA P K M U V Z : ℕ} {goal : ℕ → Prop} {B : Finset ℕ}
    (ho : Afford goal B m P K M U V)
    (lo : 2^t ≤ 2^u * 3^m) (hi : 3^(m+k) ≤ 2^(t+z))
    (win : ∀ A : Finset ℕ, A.Nonempty → (∀ x ∈ A, x%243 = 146) →
      (∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y) →
      1/2^dA < 162*density l A → ∃ x ∈ A, 1/2^F < _root_.CollatzLocal.TritCube.Path.Fan.gain x t m k B)
    (hz : V+z ≤ Z+9) :
    ∃ B' : Finset ℕ, fraction (l+2) B' ≤ 1/2^dA ∧
      Afford goal B' (l+2) (P+F+33) (K+k+2) (M+m) (U+u+33) Z := by
  refine ⟨GaleTurn.turns l (TideTurn.bad l t m k F B),?_,?_⟩
  · have hh := GaleTurn.cover win
    rw [← proportion] at hh
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact hh
  intro x he hu hx
  have hu' : x%3 ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨j,h₀,h₁,y,hr,hy,hg⟩ := GaleTurn.valid hu' he
  have hp : 0 < y := by omega
  exact galeCoded h₀ h₁ hx hr (append_group hp (offer _ m t k B) group_free ho
    (fun _ hw => pay_scale hw hy lo hi) (offer_pay hg.le)) hz

theorem galeRotate {m l t k u z F dA P K M U V : ℕ} {goal : ℕ → Prop} {B : Finset ℕ}
    (ho : Afford goal B m P K M U V)
    (lo : 2^t ≤ 2^u * 3^m) (hi : 3^(m+k) ≤ 2^(t+z))
    (win : ∀ A : Finset ℕ, A.Nonempty → (∀ x ∈ A, x%243 = 146) →
      (∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y) →
      1/2^dA < 162*density l A → ∃ x ∈ A, 1/2^F < _root_.CollatzLocal.TritCube.Path.Fan.gain x t m k B) :
    ∃ B' : Finset ℕ, fraction (l+2) B' ≤ 1/2^dA ∧
      Afford goal B' (l+2) (P+F+33) (K+k+2) (M+m) (U+u+33) (V+z+2) :=
  galeRotateTight ho lo hi win (by omega)

#print axioms galeRotateTight
#print axioms galeRotate
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Fresh
end
