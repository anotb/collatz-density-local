module
public import D37DeltaIceHailWide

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

def validAt (w : ℕ → ℕ) (G : Finset ℕ) (i : ℕ) (B : Sprout.Book) : Prop :=
  ∀ j ≤ B.initial+B.size-1, Valid (SourceCell w G i) (B.f j)

theorem knownAt (geo : Slim.Geometry) (hf : Full T 50 87) (h : Snow.Count w)
    (same : a.short = Snow.stack Snow.block.short) (hi : i < 18) :
    validAt w (Long.native T (Calendar.Raised.Pass 0)) i (a.short i) := by
  rw [same]
  exact fun _ hj => Snow.known (w:=w) (f:=Snow.block) geo (starter hf h) Snow.low hi hj

theorem oldNew {b : Sprout.Book}
    (old : ∀ i < 18, validAt w G i (a.short i)) (extra : validAt w G 17 b)
    (hi : i < 18) : validAt w G i ((replaceLast a b).short i) := by
  change validAt w G i (if i=17 then b else a.short i)
  split
  · subst i
    exact extra
  · exact old i hi

theorem fromChoice (geo : Slim.Geometry) (hf : Full T 50 87)
    (same : a.short = Snow.stack Snow.block.short) (h : Choice ws) :
    supply a ws (Long.native T (Calendar.Raised.Pass 0)) := by
  obtain ⟨w,hw,he,hc⟩ := h
  exact ⟨w,hw,he,fun i hi => knownAt geo hf hc same hi⟩

theorem fromWide (geo : Slim.Geometry) (hf : Full T 50 87)
    (same : a.short = Snow.stack Snow.block.short) (h : Better) :
    supply (replaceLast a hot) high (Long.native T (Calendar.Raised.Pass 0)) := by
  obtain ⟨w,hw,he,hc,extra⟩ := h
  have hnew : validAt w (Long.native T (Calendar.Raised.Pass 0)) 17 hot :=
    fun j hj => wideKnown hf extra hj
  exact ⟨w,hw,he,fun i hi => oldNew (a:=a) (fun _ h₀ => knownAt geo hf hc same h₀) hnew hi⟩

#print axioms fromChoice
#print axioms fromWide
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
