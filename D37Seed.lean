module

public import Level.Five.GateNarrowNativeDefs
public import Level.Five.FiltersLowWord
public import Level.Five.GateNarrowNativeTail
public import Level.Five.GateNarrowLateSeedLift

/-! The shifted 37-trit starting cylinder, before removing failed guards. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section

def address : ℕ := 231286882018804460
def center : ℝ := 426725071892609237027 / 2^69
def scale : ℝ := 3 * 2^65 * 3^37
def cut (q : ℕ) := (317*q+199)/200+77

def Heads (h L U : ℕ) : Finset BWord :=
  (allWords h).filter fun w => L ≤ ones w ∧ ones w ≤ U ∧
    center < (boff w : ℝ) ∧ (boff w : ℝ) ≤ center + 1/2^67 ∧
    headResidue 37 w = ↑address

def raw (h L U : ℕ) (pay : ℕ → ℝ) : ℝ :=
  scale * ∑ w ∈ Heads h L U, pay (ones w) / 2^h

theorem mem_Heads {w : BWord} {h L U : ℕ} :
    w ∈ Heads h L U ↔ w.length = h ∧ L ≤ ones w ∧ ones w ≤ U ∧
      center < (boff w : ℝ) ∧ (boff w : ℝ) ≤ center + 1/2^67 ∧
      headResidue 37 w = ↑address := by
  rw [Heads, mem_filter, mem_allWords]

theorem address_spec : address < 3^37 ∧ address % 3 = 2 := by decide

theorem center_spec : center = 2961/4096 + 35/2^69 ∧
    0 < center ∧ center + 1/2^67 + 1/2^78 < 1 := by norm_num [center]

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem raw_mono {h L U : ℕ} {f g : ℕ → ℝ}
    (p : ∀ l, L ≤ l → l ≤ U → f l ≤ g l) : raw h L U f ≤ raw h L U g := by
  unfold raw
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun w hw => ?_) scale_pos.le
  have hw' := mem_Heads.mp hw
  exact div_le_div_of_nonneg_right (p _ hw'.2.1 hw'.2.2.1) (by positivity)

#print axioms mem_Heads
#print axioms address_spec
#print axioms center_spec
#print axioms raw_mono

end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end
