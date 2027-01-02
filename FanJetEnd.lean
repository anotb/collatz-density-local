module
public import FanJetEndOffers
public import D37DeltaIceOne

/-!
# All cutoffs from a same-age supply and a variable prefix price

The small-cutoff power and the late visit bound meet at 2^(143999+b).
The two allocations share the same exponent P.
-/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.JetEnd
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Port

set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
set_option exponentiation.threshold 700000

open Stage.Physical.Clock.Shift.Gate.Code (Afford)

theorem ceiling {S E bad : Finset ℕ} {B h R A F k M U L a b c p P N : ℕ}
    (hB : 5 ≤ B) (age : SameAge S) (mass_bound : 5 ≤ 6*(2:ℚ)^(h+21)*mass S)
    (source : ∀ x ∈ S, 2^(B-2) ≤ x ∧ x < 2^(B+2) ∧ Odd x ∧ x%3 ≠ 0 ∧
      x%3^A ∉ bad ∧ ∃ i ≤ R, collatzAccel^[i] x = 1)
    (paid : Afford (Stage.Target E) bad A F k M U L)
    (suffix : Suffixes c E (Calendar.Raised.Pass 0))
    (hp : (2:ℕ)^c ≤ 2^p*3^531)
    (hk : k+531 ≤ B-3) (height : 10 ≤ a)
    (lo : (2:ℕ)^(a+L)*3^531 ≤ 2^(B-3+c)*3^M)
    (hi : (2:ℕ)^(B+2+c+U)*3^M ≤ 2^b*3^531)
    (clock : 100000000*15499 + 41503751*(R+(k+531)) ≤ 100000000*a + 50000000)
    (early : 12*(143999+b)+1143 ≤ 127*P)
    (price : 120+0+(h+21+F+p) ≤ P)
    (hN : 4 ≤ N) : N ≤ 2^P * CollatzInterval.D N := by
  rcases le_total N (2^(143999+b)) with sm|lg
  · exact Ice.bridge (by omega) hN early sm
  obtain ⟨W,q,o,free,passes⟩ := assemble hB source paid suffix hp hk lo hi
  rw [CollatzInterval.agrees]
  refine same_count (E:=15499) (J:=120) (D:=h+21) (Z:=143999+b)
    o height (by omega) clock price mass_bound free age (by omega) lg ?_
  intro u hu
  obtain ⟨hl,hh⟩ := o.height u hu
  apply Ice.window ((Nat.two_pow_pos _).trans_le hl) (passes u hu)
  rw [pow_add] at lg
  exact (Nat.mul_le_mul_left _ hh.le).trans lg

#print axioms ceiling
end CollatzLocal.Narrow.DensityRoute.JetEnd
end
