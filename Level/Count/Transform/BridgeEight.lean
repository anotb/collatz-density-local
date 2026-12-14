module

public import Level.Count.Transform.BridgeSpan

/-!
# The schedule with eight consecutive skips per anchor

The required minimum conductor increases with the skip. Each common
discount can therefore be tested at the leftmost anchor using it.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Bridge
open PowerLocal

def discount (u : ℕ) : ℕ :=
  if u ≤ 117 then 644 else if u ≤ 125 then 794 else if u ≤ 173 then 802 else 823

def Eight : Prop := ∀ k < 20, FullAnchor (61 + 8 * k) (discount (61 + 8 * k))

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

private theorem check61 : block 61 644 8 = true := by decide +kernel
private theorem check125 : block 125 794 8 = true := by decide +kernel
private theorem check133 : block 133 802 8 = true := by decide +kernel
private theorem check181 : block 181 823 8 = true := by decide +kernel

theorem strideEight_grid {k r : ℕ} (hr : r < 8) :
    Grid (61 + 8 * k) r (discount (61 + 8 * k)) := by
  unfold discount
  split
  · exact grid_of_block check61 (by omega) hr
  split
  · exact grid_of_block check125 (by omega) hr
  split
  · exact grid_of_block check133 (by omega) hr
  exact grid_of_block check181 (by omega) hr

theorem Eight.schedule (h : Eight) : Schedule := by
  intro v hl ht
  let k := (v - 61) / 8
  let r := (v - 61) % 8
  have hk : k < 20 := by unfold k; omega
  have hr : r < 8 := by unfold r; omega
  exact ⟨61 + 8 * k, r, discount (61 + 8 * k), by unfold k r; omega, by omega,
    strideEight_grid hr, h _ hk⟩

theorem strideEight (h : Eight) (hsmall : PowerPath.Family 128 270 300 190 44)
    (houter : OuterCase) : ShortSpan 61 228 :=
  h.schedule.span hsmall houter

end CollatzLocal.Narrow.Bridge
end
