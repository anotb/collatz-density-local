module

public import Level.Count.Main.Thin
public import Level.Count.Tree.Sprout
public import Level.Count.Tree.Range
public import Level.Count.Tree.TreeNewGrowth
public import Level.Count.Forecast.BudgetShort
public import Level.Count.Shift.SweepReady

/-!
# Counting the separate paths after the short schedule

The first 2,402 odd steps and the eight terminal sweeps use 427,326
halvings. Disjoint paths to 5 absorb 16,155 bits of the cost.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset

private theorem shrink {a b n : ℕ} (h : a = b) (hc : 2 ^ a ≤ n) : 2 ^ b ≤ n :=
  h ▸ hc

open Classical in
theorem short_count {F : Finset ℕ} (htree : NewTree.PrincipalTable)
    (h : Deficit F 2400 2402 313304 26083328) (hf : ∀ y ∈ F, Offers y)
    (N : ℕ) : ⌊(1 / 2 ^ (415241 : ℕ) : ℚ) * N⌋₊ ≤ (Five.clockBand N).card := by
  have hr := terminal_short (sweepLaw F) h
  obtain ⟨A, ha, hm, hs⟩ := NewTree.leaf_count htree
  let B := {x ∈ A | Routed F 2400 8915 427326 x}
  have sub : B ⊆ A := filter_subset _ _
  have many : 2 ^ 16155 ≤ B.card :=
    quarter_survives (L := 16155) (by decide) hr (by decide) (by decide)
      (shrink (by decide : 16157 = 2 + 16155) ha) fun x hx =>
        ⟨(hm x hx).1, (hm x hx).2.2.1⟩
  have sep : Separated B := fun x hx y hy => hs x (sub hx) y (sub hy)
  apply Gate.floor_general (by decide)
  intro hN
  rcases le_total (2 ^ (399922 + (427326 + 3804))) N with hn | hn
  · exact count_large (L := 16155) (C := 427326) (by decide) (by decide) sep many
      (fun x hx => ⟨hm x (sub hx), (mem_filter.mp hx).2⟩) hf hn
  exact sprout_interpolate hN hn (by decide)

end CollatzLocal.Narrow
end
