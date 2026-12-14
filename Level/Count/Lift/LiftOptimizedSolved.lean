module

public import Level.Count.Lift.LiftOptimizedJoint
public import Level.Count.Lift.LiftAssemble
public import Level.Count.Lift.LiftFinish
public import Level.Count.Header.HeaderShape
public import Level.Count.Header.HeaderBandSeed
public import Level.Count.Forecast.BudgetPairComplete
public import Level.Count.Selection.ProfileOptimized

/-!
# The 114-letter entry and the 398-bit mixed estimate

The receiver hypotheses are the same as for the 101-letter entry.
The two precision tables now end at 2402 odd steps and 313304 halvings.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay.Optimized

open Gauss

theorem normal398 : NormalBounds chart398.data :=
  fun _ h => Gauss.Mesh.normal_table h

theorem geometry398 (i : ℕ) (hi : i < chart398.data.profiles) :
    Geometry (chart398.data.profile i) := optimizedGeometry i hi

theorem allocated398 : AllocationData chart398.data := by
  apply Prepared.allocations
  apply prepared_of_schedules Pair.pair_interval geometry398
  intro a ha x y e hx he u hu
  have h := (geometry398 a ha).regular
  exact ⟨low_shape h x y e hx he hu, fun j hj => high_shape h x y e j hx he hj hu⟩

theorem law398 (G : Finset ℕ) {q : ℕ} (hq : 600 ≤ q) : Laws chart398 G q := by
  apply LocalLaws.laws _ _ hq
  exact allocated398.localLaws normal398 (fun a _ => unpack_mass 1160 packedProfiles 15325
    packedLower packedUpper a)

theorem mixed398 {G F : Finset ℕ}
    (hg : 138 * 3 ^ 559 ≤ 10000 * G.card)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739)
    (loss : LiftLoss G F 600 1800 512) :
    Deficit F 2400 2402 313304 26083328 :=
  joint398 (Fold.Header.deficit114 hg hG) loss
    (law398 G (by decide)) (law398 F (by decide))

private theorem unscale {F : Finset ℕ} {q R C d k n i : ℕ}
    (h : Deficit F q R C d) (hi : i = 1 ∨ i = 2)
    (hd : d = k * 65536) (hn : q + R - 1 = n) :
    bad F q R C i * 2 ^ k ≤ 3 ^ n := by
  apply le_of_pow_le_pow_left₀ (by decide : (65536 : ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow, ← pow_mul (2 : ℕ) k 65536, ← hd, ← hn]
  exact h i hi

/-- The same result in counts, with the power of two unscaled. -/
theorem count398 {G F : Finset ℕ}
    (hg : 138 * 3 ^ 559 ≤ 10000 * G.card)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739)
    (loss : LiftLoss G F 600 1800 512) {i : ℕ} (hi : i = 1 ∨ i = 2) :
    bad F 2400 2402 313304 i * 2 ^ 398 ≤ 3 ^ 4801 :=
  unscale (mixed398 hg hG loss) hi (by decide) (by decide)

end CollatzLocal.Narrow.LiftReplay.Optimized
end
