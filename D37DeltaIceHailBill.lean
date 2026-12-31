module
public import D37DeltaIceHailSupply

/-! Separate certificates for the ordinary thresholds and for a band
in which seven tenths of the initial classes meet one tolerance. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Hail
open Orchard
open _root_.CollatzLocal.Fold.Header
open Summit (Cell SourceCell advance stairs)
open Lite (Valid Coarse Advance mem_coarse)
open Ladder (shares)
set_option maxRecDepth 17200
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 800000

variable {T i j : ℕ} {w : ℕ → ℕ} {G : Finset ℕ} {a : Family} {ws : List (ℕ → ℕ)}

theorem useOne {z : ℕ} (good : supply a ws G) (h : fees a z j ws = true) :
    Valid (Cell G 1560) (a.long.f j) := by
  obtain ⟨w,hw,he,hc⟩ := good
  simp only [fees,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hk,hb,hd⟩,hv⟩,hi⟩ := h
  unfold Valid
  rw [hk,hb,hd]
  refine stairs he G z (hi w hw) ?_
  intro i hlt
  have hm := Prior.scan_at hv (Nat.zero_le i) (by omega)
  simp only [Premium.need,Bool.and_eq_true,Family.inputs] at hm
  have ha : Advance (SourceCell w G i) := advance (Coarse G 340 (w i)) 340
  exact ha (hc i hlt (Premium.ref z i) (of_decide_eq_true hm.1.1.1))
    (of_decide_eq_true hm.1.1.2) (of_decide_eq_true hm.1.2) (of_decide_eq_true hm.2)

theorem useBill {y : ℕ → ℕ} {b : Sprout.Book}
    (reg : supply a cold G) (alt : supply (replaceLast a b) high G ∨ supply a other G)
    (e : check a b y j = true) :
    Valid (Cell G 1560) (a.long.f j) := by
  unfold check at e
  split at e
  · exact useOne (a:=a) (z:=a.point j) (j:=j) reg e
  rw [Bool.and_eq_true] at e
  rcases alt with hw|hw
  · exact useOne (a:=replaceLast a b) (j:=j) (z:=y j) hw e.2
  · exact useOne (a:=a) (j:=j) (z:=a.point j) hw e.1

#print axioms useOne
#print axioms useBill
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
