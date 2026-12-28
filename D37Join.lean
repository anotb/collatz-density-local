module
public import D37Final
public import D37Stage
public import D37Aperture
public import D37Source
public import D37Prune

/-! The final density estimate from the analytic constructions. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port

open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {E X : Finset ℕ} {good : ℕ → Prop} {pay v : ℕ → ℝ}

theorem retained (h : Source.Crossings X pay v) (hv : Prune.Envelope X v)
    (hb : Stage.fraction 2091 E ≤ Stage.initialCap)
    (hd : Stage.Comparisons (Stage.Target E)) :
    ∃ B S : Finset ℕ, Prune.Supply B S ∧
      ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19802 6881 20410 292 55 := by
  obtain ⟨B,he,ha⟩ := Stage.five hb hd
  obtain ⟨S,hs⟩ := Prune.prune h hv he Aperture.bound
  exact ⟨B,S,hs,fun x hx =>
    Stage.rotated ha (hs.source _ hx).2.2.1.pos (hs.unit _ hx) (hs.rotation _ hx)⟩

theorem join (hw : Power) (h : Source.Construction X pay v)
    (hv : Prune.Envelope X v) (hb : Stage.fraction 2091 E ≤ Stage.initialCap)
    (hd : Stage.Comparisons (Stage.Target E)) (hc : Suffixes E good)
    (ht : TerminalVisits good 63441 63832 1959) (N : ℕ) :
    ⌊(1/2^(37547 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card := by
  obtain ⟨B,S,hs,hp⟩ := retained (Source.crossings h) hv hb hd
  exact finish hw hs hp hc ht N

#print axioms retained
#print axioms join

end CollatzLocal.Narrow.DensityRoute.Port
end
