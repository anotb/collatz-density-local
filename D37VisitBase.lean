module

public import Level.Five.GateNarrowErrorEvents
public import Level.Five.GateNarrowActivePair
public import Level.Five.GateNarrowFourthTime

/-! The eight openings of the 1560-trit calendar. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Window where
  date : ℕ
  low : ℕ
  high : ℕ

def first : Fin 8 → Window
  | 0 => ⟨2665,1253,1342⟩
  | 1 => ⟨2679,1260,1349⟩
  | 2 => ⟨2693,1267,1356⟩
  | 3 => ⟨2704,1272,1361⟩
  | 4 => ⟨2717,1279,1368⟩
  | 5 => ⟨2736,1288,1377⟩
  | 6 => ⟨2744,1292,1381⟩
  | 7 => ⟨2763,1302,1391⟩
def quote : Fin 8 → ℕ
  | 0 => 103087
  | 1 => 102883
  | 2 => 102023
  | 3 => 101079
  | 4 => 101454
  | 5 => 100566
  | 6 => 100080
  | 7 => 101716
def Eligible (w : Window) (ξ : ℝ) (A : Finset BWord) : Prop :=
  0 ≤ ξ ∧ ξ ≤ 3/4 ∧ ∀ u ∈ A,
    u.length = w.date ∧ w.low ≤ ones u ∧ ones u ≤ w.high ∧
    ξ ≤ (boff u : ℝ) ∧ (boff u : ℝ) ≤ ξ + 1/2^67 + 1/2^79 - 500/2^100

noncomputable def initial (A : Finset BWord) (z : ℕ) : ℝ :=
  Active.scale * refHead 1560 A (z : ResidueGroup 1560)

def Pass (z : ℕ) : Prop :=
  ∃ (k : Fin 8) (ξ : ℝ) (A : Finset BWord), Eligible (first k) ξ A ∧
    (quote k : ℝ) / 10000 ≤ initial A z


theorem first_bound : ∀ i, (first i).high < 1560 ∧ (first i).date < 3000 := by
  decide +kernel

theorem quote_sum : (∑ k, quote k) = 8 * 101611 := by
  decide +kernel

theorem pass_of_mean {z : ℕ} {ξ : ℝ} {A : Fin 8 → Finset BWord}
    (he : ∀ k, Eligible (first k) ξ (A k))
    (h : 101611/10000 ≤ (∑ k, initial (A k) z)/8) : Pass z := by
  by_contra hn
  have hs (k : Fin 8) (_ : k ∈ (univ : Finset (Fin 8))) :
      initial (A k) z < (quote k : ℝ)/10000 :=
    lt_of_not_ge fun hh => hn ⟨k,ξ,A k,he k,hh⟩
  have ht := sum_lt_sum_of_nonempty univ_nonempty hs
  rw [← sum_div, ← Nat.cast_sum, quote_sum] at ht
  norm_num at ht
  linarith

theorem initial_mod (A : Finset BWord) (t : ℕ) :
    initial A (t % 3^1560) = initial A t := by
  unfold initial
  rw [show ((t % 3^1560 : ℕ) : ResidueGroup 1560) = (t : ResidueGroup 1560) from
    ZMod.natCast_mod t (3^1560)]


#print axioms first_bound
#print axioms quote_sum
#print axioms pass_of_mean
#print axioms initial_mod

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end
