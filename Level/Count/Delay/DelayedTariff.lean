module

public import Level.Count.Delay.DelayedMix
public import Level.Count.Shift.WalshCapsDefs

/-!
# Unit costs for the delayed packet

The coordinate x is 900 minus the remaining depth. The price follows
the reciprocal weight up to the first live count. Beyond that point we
continue with the upper slope of the high-conductor branch.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed
open Finset Five FourRoute.Harper
noncomputable section

def price (x : ℕ) : ℝ :=
  if x ≤ 899 then 1 / unmarkedWeight (min 435 (909 - x))
  else (2037 / 2000 : ℝ) ^ (x - 899) / unmarkedWeight 10

theorem price_pos (x : ℕ) : 0 < price x := by
  rw [price]
  split
  · exact one_div_pos.mpr (unmarkedWeight_pos _)
  exact div_pos (by positivity) (unmarkedWeight_pos _)

def swing (i : ℕ) (S Q T : ℝ) : ℝ :=
  if i < 3 then min (√(Orbit.energy i * Q))
    (min (Orbit.floorA i * S + Orbit.capA i * T) (Orbit.floorB i * S + Orbit.capB i * T))
  else √(Orbit.energy i * Q)

def Fare (M x : ℕ) (B D : ℝ) : Prop :=
  ∀ b : ZMod (2 ^ 16), IsUnit b → ∀ z : ℝ, 0 ≤ z →
    (∑ l ∈ range (M + 1), min (Swap.p M l)
      (‖Kraw.countMass M 15 l b‖ + z * (ball M l : ℝ) / 2 ^ M) * price (x + l)) ≤ B + z * D

def SumsRule : Prop :=
  ∀ {M x L n : ℕ} {B D : ℝ} {S Q T : ℕ → ℝ},
  16 ≤ M → n ≤ 287 → L + n ≤ M →
  (∀ i < 16, ∑ l ∈ range (n + 1), |kernel M i (L + l)| * price (x + L + l) ≤ S i) →
  (∀ i < 16, ∑ l ∈ range (n + 1), (|kernel M i (L + l)| * price (x + L + l)) ^ 2 ≤ Q i) →
  (∀ i < 16, ∀ l ≤ n, |kernel M i (L + l)| * price (x + L + l) ≤ T i) →
  (∑ l ∈ range (n + 1), (ball M (L + l) : ℝ) / 2 ^ M * price (x + L + l) ≤ D) →
  (∑ i ∈ range 16, swing i (S i) (Q i) (T i)) +
    (∑ l ∈ range (M + 1), if L ≤ l ∧ l ≤ L + n then 0 else Swap.p M l * price (x + l)) ≤ B →
  Fare M x B D

end
end CollatzLocal.Narrow.Delayed
end
