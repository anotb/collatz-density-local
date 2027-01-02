module
public import DuskSupportGates
public import D37DeltaIceHailBill
import all D37DeltaIceHailBase

/-!
# Preserving the short and long tables under incomplete coverage

The costs passed to the remaining tables are unchanged after correcting
the input quotas. The exceptional last row uses the same geometric bound.
-/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.DuskSupport
open Orchard
open Hail (supply hot hotFirst check hotRows validAt oldNew replaceLast
  cold high other useBill)
open Summit (Cell SourceCell advance)
open Lite (Valid Coarse Advance mem_coarse)
open Ladder (shares)
set_option maxRecDepth 17200
set_option maxHeartbeats 3400000
set_option exponentiation.threshold 800000

variable {T n i j : ℕ} {w : ℕ → ℕ} {G : Finset ℕ} {a : Family} {ws : List (ℕ → ℕ)}

theorem starter (hf : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n) (h : Count w) :
    Ladder.Entry w shares 18 (Long.native T (Calendar.Raised.Pass 0)) := by
  intro i hi d hd
  obtain ⟨A,hr,hu⟩ := h i hi
  exact transfer_rate (q:=340) (w:=w i) (ppm:=shares i) hf hn (by decide) (by decide) d hd hr hu

theorem base {z : ℕ} (hf : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n)
    (he : (1000000-700000:ℕ)^65536 * 2^z ≤ 1000000^65536)
    (extra : IceSplit.CoarseResult (w 17) (quote 700000)) :
    SourceCell w (Long.native T (Calendar.Raised.Pass 0)) 17 0 0 z := by
  let G := Long.native T (Calendar.Raised.Pass 0)
  unfold SourceCell
  intro d hd
  obtain ⟨B,hb,hy⟩ := extra
  obtain ⟨A,ha,hx⟩ := transfer_rate (q:=340) (w:=w 17) (ppm:=700000) hf hn
    (by decide) (by decide) d hd hb hy
  have hmem (x : ℕ) (hz : x ∈ A) :
      x < 3^(340+50) ∧ x%3=d ∧ x ∈ Coarse G 340 (w 17) := by
    obtain ⟨hl,he,hg⟩ := hx x hz
    exact ⟨hl,he,mem_coarse.mpr ⟨hl,hg⟩⟩
  exact Hail.initial_price (p:=700000) he ha (Hail.init_card (by decide) hmem)


theorem wideRoot (hf : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n)
    (extra : IceSplit.CoarseResult (w 17) (quote 700000)) :
    Valid (SourceCell w (Long.native T (Calendar.Raised.Pass 0)) 17) (hot.f 0) := by
  unfold Valid
  rw [hotFirst.1,hotFirst.2.1,hotFirst.2.2]
  exact base hf hn Hail.scale extra

theorem wideKnown (hf : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n)
    (extra : IceSplit.CoarseResult (w 17) (quote 700000))
    (hj : j ≤ hot.initial+hot.size-1) :
    Valid (SourceCell w (Long.native T (Calendar.Raised.Pass 0)) 17) (hot.f j) := by
  let G := Long.native T (Calendar.Raised.Pass 0)
  have hc : Advance (SourceCell w G 17) := advance (Coarse G 340 (w 17)) 340
  refine IceBud.deriveDirect (A:=hot) shortSound hotRows hc (IceBud.route _) ?_ ?_
  · intro j hj
    change j < 1 at hj
    rw [show j=0 by omega]
    exact wideRoot hf hn extra
  · change j ≤ 1+2956-1 at hj
    change j < 1+2956
    omega

theorem knownAt (geo : Slim.Geometry) (hf : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n) (h : Count w)
    (same : a.short = Snow.stack Snow.block.short) (hi : i < 18) :
    validAt w (Long.native T (Calendar.Raised.Pass 0)) i (a.short i) := by
  rw [same]
  exact fun _ hj => Snow.known (w:=w) (f:=Snow.block) geo (starter hf hn h) Snow.low hi hj

theorem fromChoice (geo : Slim.Geometry) (hf : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n)
    (same : a.short = Snow.stack Snow.block.short) (h : Choice ws) :
    supply a ws (Long.native T (Calendar.Raised.Pass 0)) := by
  obtain ⟨w,hw,he,hc⟩ := h
  exact ⟨w,hw,he,fun i hi => knownAt geo hf hn hc same hi⟩

theorem fromWide (geo : Slim.Geometry) (hf : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n)
    (same : a.short = Snow.stack Snow.block.short) (h : Better) :
    supply (replaceLast a hot) high (Long.native T (Calendar.Raised.Pass 0)) := by
  obtain ⟨w,hw,he,hc,extra⟩ := h
  have hnew : validAt w (Long.native T (Calendar.Raised.Pass 0)) 17 hot :=
    fun j hj => wideKnown hf hn extra hj
  exact ⟨w,hw,he,fun i hi => oldNew (a:=a) (fun _ h₀ => knownAt geo hf hn hc same h₀) hnew hi⟩

theorem reach {y : ℕ → ℕ} (geo : Slim.Geometry) (hf : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n)
    (same : a.short = Snow.stack Snow.block.short)
    (bill : Lite.pack (check a hot y) 0 a.long.initial = true)
    (shape : Lite.pack a.long.wire 0 a.long.nt = true)
    (rows : Lite.pack (IceFlower.runTest a.long) a.long.initial a.size = true)
    (hj : j < a.long.initial+a.size) :
    Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (a.long.f j) := by
  let G := Long.native T (Calendar.Raised.Pass 0)
  have reg : supply a cold G := fromChoice geo hf hn same (regular Slim.variance)
  have alt : supply (replaceLast a hot) high G ∨ supply a other G := by
    rcases larger Slim.variance with hw|hw
    · exact Or.inl (fromWide geo hf hn same hw)
    · exact Or.inr (fromChoice geo hf hn same hw)
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < a.long.initial
    · have e := Lite.in_pack bill (Nat.zero_le j) (by omega)
      exact useBill (a:=a) (y:=y) (b:=hot) (j:=j) reg alt e
    · have e := Lite.in_pack rows (Nat.le_of_not_gt h) hj
      simp only [IceFlower.runTest,Bool.and_eq_true,decide_eq_true_eq] at e
      exact IceFlower.apply51 (advance G 1560) (IceFlower.route G) (fun i hi => ih i hi (by omega))
        (Lite.in_pack shape (Nat.zero_le _) (by rw [Nat.zero_add];exact e.1)) e.2


#print axioms starter
#print axioms fromChoice
#print axioms fromWide
#print axioms reach
end CollatzLocal.Narrow.DensityRoute.Port.DuskSupport
end
