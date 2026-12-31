module
public import D37DeltaIceBudLaw
public import D37DeltaIceWinner

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Frost
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

open _root_.CollatzLocal.Five _root_.CollatzLocal.Fold.Header
open Summit (Cell SourceCell advance first_cell stairs)
open Ladder (widths)
open Lite (Valid Coarse Advance)

def stage (a : Family) (old : Nat → Nat) (n j : Nat) :=
  if a.long.ref j < n+1 then a.long.anchor old n j else a.launch j

def layer (a : Family) (i : Nat) :=
  IceBud.Checks (a.short i) (series.short i).f
    ((series.short i).initial+(series.short i).size-1)

structure Verified (a : Family) (old : Nat → Nat) (n : Nat) : Prop where
  low : ∀ i < 18, layer a i
  high : Lite.pack (stage a old n) 0 a.long.initial = true
  shapes : Lite.pack a.long.wire 0 a.long.nt = true
  proofs : Lite.pack (IceFlower.runTest a.long) a.long.initial a.size = true

variable {a : Family} {old : Nat → Nat} {n j : Nat} {T : ℕ}

theorem reach (geo : Slim.Geometry) (hf : Full T 50 87) (r : Verified a old n)
    (init : ∀ i ≤ n, Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (old i))
    (hj : j < a.long.initial+a.size) :
    Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (a.long.f j) := by
  let G := Long.native T (Calendar.Raised.Pass 0)
  have hc (i : ℕ) (_hi : i < 18) : Advance (SourceCell widths G i) :=
    advance (Coarse G 340 (widths i)) 340
  have hh (i : ℕ) (hi : i < 18) (j : ℕ) (hj : j ≤ Slim.ledger.top i) :
      Valid (SourceCell widths G i) (Slim.ledger.coarse i j) :=
    Slim.sheet_sound Slim.ready rfl hi (hc _ hi) (Slim.laws geo _ 340)
      (first_cell Slim.ready (Slim.entries Slim.variance hf) hi) hj
  have start (i : ℕ) (hi : i < 18) (j : ℕ)
      (hj : j ≤ (series.short i).initial+(series.short i).size-1) :
      Valid (SourceCell widths G i) ((series.short i).f j) := by
    have h := rootsReady i hi
    have hpos := h.pos
    exact Sprout.Book.run h (hc _ hi) (Bud.law _) (hh i hi) (by omega)
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < a.long.initial
    · have e := Lite.in_pack r.high (Nat.zero_le j) (by omega)
      unfold stage at e
      split at e
      · simp only [Flower.Book.anchor,decide_eq_true_eq] at e
        unfold Valid
        rw [e.2.1,e.2.2.1,e.2.2.2]
        exact init _ e.1
      simp only [Family.launch,Bool.and_eq_true,decide_eq_true_eq] at e
      obtain ⟨⟨⟨hk,hb,hd⟩,hi⟩,hw⟩ := e
      unfold Valid
      rw [hk,hb,hd]
      refine stairs Slim.ready.terminal G _ hi ?_
      intro i hi
      have hm := Prior.scan_at hw (Nat.zero_le i) (by omega)
      simp only [Premium.need,Bool.and_eq_true,decide_eq_true_eq] at hm
      have ht := r.low i hi
      unfold layer at ht
      have hl := hm.1.1.1
      change Premium.ref (a.point j) i ≤ (a.short i).initial+(a.short i).size-1 at hl
      have hd := ht.pos
      exact hc i hi (IceBud.derive ht (hc i hi) (IceBud.route _) (start i hi) (j:=Premium.ref (a.point j) i)
        (by omega)) hm.1.1.2 hm.1.2 hm.2
    · have e := Lite.in_pack r.proofs (Nat.le_of_not_gt h) hj
      simp only [IceFlower.runTest,Bool.and_eq_true,decide_eq_true_eq] at e
      exact IceFlower.apply51 (advance G 1560) (IceFlower.route G) (fun i hi => ih i hi (by omega))
        (Lite.in_pack r.shapes (Nat.zero_le _) (by rw [Nat.zero_add];exact e.1)) e.2


def past (i : ℕ) := if i < 7870 then q18Cell i else IceBook.book.f (i-7870)

theorem prior (geo : Slim.Geometry) (hf : Full T 50 87) :
    ∀ i ≤ 17188, Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (past i) := by
  have ha (j : ℕ) (hj : j ≤ 7869) :
      Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (q18Cell j) :=
    support geo hf certified (j:=j) (hj.trans_lt (by decide))
  intro i hi
  unfold past
  split
  · exact ha i (by omega)
  · have hh := IceFlower.derive IceBook.pass (Summit.advance _ 1560) (IceFlower.route _) ha
      (j:=i-7870) (by change i-7870 < 2509+6810; omega)
    exact hh

#print axioms reach
#print axioms prior
end CollatzLocal.Narrow.DensityRoute.Port.Frost
end
