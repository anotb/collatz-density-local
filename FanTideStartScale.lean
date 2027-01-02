module
public import FanTideStartRows
import Mathlib.Tactic.Positivity

/-! Multiplying the two entering fractions by 1/2 and 1/4 preserves the
price inequalities and decreases the final fraction by a factor of 16. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Melt.TideStart
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
set_option maxRecDepth 18000
set_option maxHeartbeats 130000000
set_option exponentiation.threshold 2000000

theorem scaleTest {p : Config} {r : Sheet} {f g : ℕ → ℚ} {N j : ℕ} {s : ℚ}
    (hs : 0 < s) (test : Test p r f g N j)
    (h : 2^24 / (3:ℚ)^p.m ≤ f j / s) :
    Test p r (fun i => f i / s) (fun i => g i / s^2) N j := by
  refine ⟨h,?_⟩
  have key : tally (fun i => r.inc i * (g (j+i) / s^2)) (N-j) =
      tally (fun i => r.inc i * g (j+i)) (N-j) / s^2 := by
    rw [tally_range,tally_range,Finset.sum_div]
    exact sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  rw [div_pow,← mul_div_assoc,key,← mul_div_assoc]
  exact div_lt_div_of_pos_right test.2 (by positivity)

namespace D94
def f0 (j : ℕ) : ℚ := D90.f0 j / 2
def f1 (j : ℕ) : ℚ := D90.f1 j / 4
def f2 (j : ℕ) : ℚ := D90.f2 j / 4^2

theorem lo1 : ∀ j : Fin 51, 2^24 / (3:ℚ)^p1.m ≤ f0 j := by decide +kernel
theorem lo2 : ∀ j : Fin 51, 2^24 / (3:ℚ)^p2.m ≤ f1 j := by decide +kernel

theorem transfer {E : Finset ℕ} (hi : Stage.fraction 2091 E ≤ 55978059/(100000000*2^23))
    (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    Progress (Target E) 3762 4864 1671 4899 118 22 (1 / 2^94) := by
  have h0 : Budget 51 (Target E) 2091 0 0 0 0 0 f0 :=
    ⟨0,by decide,E,hi.trans (by decide +kernel : (55978059/(100000000*2^23)) ≤ f0 0),initial E⟩
  have r1ok (j : Fin 51) : Test p1 r1 f0 f1 51 j := by
    have tt := scaleTest (s:=2) (by decide) (D90.r1ok j) (lo1 j)
    rw [show (2:ℚ)^2=4 by decide] at tt
    exact tt
  have r2ok (j : Fin 51) : Test p2 r2 f1 f2 51 j :=
    scaleTest (s:=4) (by decide) (D90.r2ok j) (lo2 j)
  have h1 := trimStep (p:=p1) (N:=51) (g:=f1) h (.inl rfl) good1 (by decide)
    (fun j hj => r1ok ⟨j,hj⟩) h0
  have h2 := trimStep (p:=p2) (N:=51) (g:=f2) h (.inr (.inl rfl)) good2 (by decide)
    (fun j hj => r2ok ⟨j,hj⟩) h1
  exact trimSpend (D:=1/2^94) h2 (fun _ _ => (by decide +kernel : f2 0 ≤ 1/2^94))

#print axioms transfer
end D94

namespace D100
def f0 (j : ℕ) : ℚ := D96.f0 j / 2
def f1 (j : ℕ) : ℚ := D96.f1 j / 4
def f2 (j : ℕ) : ℚ := D96.f2 j / 4^2

theorem lo1 : ∀ j : Fin 51, 2^24 / (3:ℚ)^p1.m ≤ f0 j := by decide +kernel
theorem lo2 : ∀ j : Fin 51, 2^24 / (3:ℚ)^p2.m ≤ f1 j := by decide +kernel

theorem transfer {E : Finset ℕ} (hi : Stage.fraction 2091 E ≤ 79209319/(100000000*2^25))
    (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    Progress (Target E) 3762 4864 1671 4899 118 22 (1 / 2^100) := by
  have h0 : Budget 51 (Target E) 2091 0 0 0 0 0 f0 :=
    ⟨0,by decide,E,hi.trans (by decide +kernel : (79209319/(100000000*2^25)) ≤ f0 0),initial E⟩
  have r1ok (j : Fin 51) : Test p1 r1 f0 f1 51 j := by
    have tt := scaleTest (s:=2) (by decide) (D96.r1ok j) (lo1 j)
    rw [show (2:ℚ)^2=4 by decide] at tt
    exact tt
  have r2ok (j : Fin 51) : Test p2 r2 f1 f2 51 j :=
    scaleTest (s:=4) (by decide) (D96.r2ok j) (lo2 j)
  have h1 := trimStep (p:=p1) (N:=51) (g:=f1) h (.inl rfl) good1 (by decide)
    (fun j hj => r1ok ⟨j,hj⟩) h0
  have h2 := trimStep (p:=p2) (N:=51) (g:=f2) h (.inr (.inl rfl)) good2 (by decide)
    (fun j hj => r2ok ⟨j,hj⟩) h1
  exact trimSpend (D:=1/2^100) h2 (fun _ _ => (by decide +kernel : f2 0 ≤ 1/2^100))

#print axioms transfer
end D100

end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Melt.TideStart
end
