module
public import D37DeltaBloomBudForm
public import D37DeltaBloomFlowerForm
public import D37LadderLimits

/-! Each of the short comparison tables can be used at any of its
entries. The fine table starts by selecting one entry in each of the
eighteen tables, all at the same clock and rank. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port
open Lite (K B D Valid Advance)
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

namespace Sprout
open Bud (Template apply_template)
structure Book where
  f : Nat → Nat
  ref : Nat → Nat
  shapes : Nat → Template
  nt : Nat
  initial : Nat
  size : Nat

def Book.wire (A : Book) (i : Nat) : Bool := (A.shapes i).wire
def Book.test (A : Book) (j : Nat) : Bool :=
  let z := A.ref j
  decide (z%256 < A.nt) && (A.shapes (z%256)).test A.f z j
def Book.anchor (A : Book) (old : Nat → Nat) (n j : Nat) : Bool :=
  let i := A.ref j
  let y := old i
  decide (i ≤ n ∧ K (A.f j) = K y ∧ B (A.f j) = B y ∧ D (A.f j) = D y)
structure Book.Ready (A : Book) (old : Nat → Nat) (n : Nat) : Prop where
  shapes : Lite.pack A.wire 0 A.nt = true
  anchors : Lite.pack (A.anchor old n) 0 A.initial = true
  proofs : Lite.pack A.test A.initial A.size = true
  pos : 0 < A.initial + A.size

theorem Book.run {A : Book} {old : Nat → Nat} {n j : Nat} {P : Nat → Nat → Nat → Prop}
    (r : A.Ready old n) (adv : Advance P) (law : Bud.Law P)
    (initial : ∀ i ≤ n, Valid P (old i))
    (hj : j < A.initial+A.size) : Valid P (A.f j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < A.initial
    · have e := Lite.in_pack r.anchors (Nat.zero_le j) (by omega)
      simp only [anchor,decide_eq_true_eq] at e
      unfold Valid
      rw [e.2.1,e.2.2.1,e.2.2.2]
      exact initial _ e.1
    · have e := Lite.in_pack r.proofs (Nat.le_of_not_gt h) hj
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at e
      exact apply_template adv law (fun i hi => ih i hi (by omega))
        (Lite.in_pack r.shapes (Nat.zero_le _) (by rw [Nat.zero_add]; exact e.1)) e.2
#print axioms Book.run
end Sprout

namespace Orchard
open Ladder (widths Stair)
structure Family where
  short : Nat → Sprout.Book
  long : Flower.Book
  point : Nat → Nat
  size : Nat

def Family.inputs (a : Family) : Lite.Witness where
  profile := fun _ => 0
  coarse i := (a.short i).f
  top i := (a.short i).initial+(a.short i).size-1
  fine := a.point

def Family.launch (a : Family) (j : Nat) : Bool :=
  let z := a.point j
  decide (K (a.long.f j) = K z ∧ B (a.long.f j) = B z ∧ D (a.long.f j) = D z) &&
    Ladder.invoice widths 18 z && Prior.scan (Premium.need a.inputs z) 0 18

structure Ready (a : Family) (s : Lite.Witness) : Prop where
  localData : ∀ i < 18, (a.short i).Ready (s.coarse i) (s.top i)
  launch : Lite.pack a.launch 0 a.long.initial = true
  shapes : Lite.pack a.long.wire 0 a.long.nt = true
  proofs : Lite.pack a.long.test a.long.initial a.size = true

variable {a : Family} {s : Lite.Witness}
  {P : Nat → Nat → Nat → Prop} {C : Nat → Nat → Nat → Nat → Prop}
theorem run (r : Ready a s)
    (start : ∀ i<18, ∀ j ≤ s.top i, Valid (C i) (s.coarse i j))
    (up : ∀ i<18, Advance (C i)) (small : ∀ i<18, Bud.Law (C i))
    (stair : Stair widths 18 C P) (adv : Advance P) (law : Flower.Law P)
    {j : Nat} (hj : j<a.long.initial+a.size) : Valid P (a.long.f j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < a.long.initial
    · have e := Lite.in_pack r.launch (Nat.zero_le j) (by omega)
      simp only [Family.launch,Bool.and_eq_true,decide_eq_true_eq] at e
      obtain ⟨⟨⟨hk,hb,hd⟩,hi⟩,hw⟩ := e
      unfold Valid
      rw [hk,hb,hd]
      refine stair _ hi ?_
      intro i hi
      have hm := Prior.scan_at hw (Nat.zero_le i) (by omega)
      simp only [Premium.need,Bool.and_eq_true,decide_eq_true_eq] at hm
      have ht := r.localData i hi
      have hl := hm.1.1.1
      change Premium.ref (a.point j) i ≤ (a.short i).initial+(a.short i).size-1 at hl
      have hd := ht.pos
      exact up i hi (Sprout.Book.run ht (up i hi) (small i hi) (start i hi) (j:=Premium.ref (a.point j) i)
        (by omega)) hm.1.1.2 hm.1.2 hm.2
    · have e := Lite.in_pack r.proofs (Nat.le_of_not_gt h) hj
      simp only [Flower.Book.test,Bool.and_eq_true,decide_eq_true_eq] at e
      exact Flower.apply_template adv law (fun i hi => ih i hi (by omega))
        (Lite.in_pack r.shapes (Nat.zero_le _) (by rw [Nat.zero_add];exact e.1)) e.2

#print axioms run
end Orchard
end CollatzLocal.Narrow.DensityRoute.Port
end
