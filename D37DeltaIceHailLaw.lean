module
public import D37DeltaIceHailBill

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

theorem reach {y : ℕ → ℕ} (geo : Slim.Geometry) (hf : Full T 50 87)
    (same : a.short = Snow.stack Snow.block.short)
    (bill : Lite.pack (check a hot y) 0 a.long.initial = true)
    (shape : Lite.pack a.long.wire 0 a.long.nt = true)
    (rows : Lite.pack (IceFlower.runTest a.long) a.long.initial a.size = true)
    (hj : j < a.long.initial+a.size) :
    Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (a.long.f j) := by
  let G := Long.native T (Calendar.Raised.Pass 0)
  have reg : supply a cold G := fromChoice geo hf same (regular Slim.variance)
  have alt : supply (replaceLast a hot) high G ∨ supply a other G := by
    rcases larger Slim.variance with hw|hw
    · exact Or.inl (fromWide geo hf same hw)
    · exact Or.inr (fromChoice geo hf same hw)
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < a.long.initial
    · have e := Lite.in_pack bill (Nat.zero_le j) (by omega)
      exact useBill (a:=a) (y:=y) (b:=hot) (j:=j) reg alt e
    · have e := Lite.in_pack rows (Nat.le_of_not_gt h) hj
      simp only [IceFlower.runTest,Bool.and_eq_true,decide_eq_true_eq] at e
      exact IceFlower.apply51 (advance G 1560) (IceFlower.route G) (fun i hi => ih i hi (by omega))
        (Lite.in_pack shape (Nat.zero_le _) (by rw [Nat.zero_add];exact e.1)) e.2

#print axioms reach
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
