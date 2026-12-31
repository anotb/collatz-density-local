module
public import D37DeltaBloomJoiner
public import D37DeltaIceLines

/-! New timings and charges. A template's coverage, cut positions and
packet checks are unchanged, so the original proofs can be reused. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.IceBud
open Bud
open Graph (R)
open IceLine (frontCost)
open BloomMasks (rank clearance supported Angle)
open Lite (K B D Valid Advance)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def earlier (h t : Nat) : Nat := (h+51-60*t)/8
def need (d x y : Nat) : Nat := d+1-(2*x+y)/3

structure FitsPacket (P : Nat → Nat → Nat → Prop) (k b g : Nat) (p : Packet) : Prop where
  len : p.f < p.h
  mobile : supported p.v
  alone : supported p.w
  room : clearance p.w ≤ p.f
  angle : Angle (p.h-p.f) p.v p.s.c
  angle' : Angle (p.h-p.f) p.w p.s.d
  ready : p.s.ok = true
  solo : rank p.w ≤ k
  fits : p.h-p.f ≤ p.s.width
  clock : earlier p.h (rank p.w) ≤ b
  prior : P (k-rank p.w) (b-earlier p.h (rank p.w)) p.old

structure FitsChain (P : Nat → Nat → Nat → Prop) (k b g : Nat) (a : Chain) : Prop where
  ne : a.ps ≠ []
  sep : separated (localWidth k) a.ps
  pos : 0 < ranks a.ps
  rank : ranks a.ps ≤ k
  clock : earlier (top a.ps) (ranks a.ps) ≤ b
  prior : P (k-ranks a.ps) (b-earlier (top a.ps) (ranks a.ps)) a.old
  each : ∀ p ∈ a.ps, FitsPacket P k b g p

structure Good51 (P : Nat → Nat → Nat → Prop) (k b d g x y : Nat) (cs : List Chain) : Prop where
  pos : 0 < k
  limit : k ≤ 37
  dlo : 0 < d
  dhi : d ≤ 30*65536
  below : 0 < g
  time : 6 ≤ b
  correction : P (k-1) b x
  upper : P (k-1) (b-6) y
  each : ∀ a ∈ cs, FitsChain P k b g a
  cover : ∀ i < localWidth k - 64, g ≤ (cs.map (Chain.hit (localWidth k) i)).sum
  bill : (cs.map (Chain.fee d)).sum < g*R*(d-frontCost (need d x y))

def Law51 (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ (k b d g x y : Nat) (cs : List Chain), Good51 P k b d g x y cs → P k b d

def fitsBack (f : Nat → Nat) (z j k b : Nat) (a : Chain) : Bool :=
  allowed f z j k b (ranks a.ps) (earlier (top a.ps) (ranks a.ps)) a.old &&
  a.ps.all (fun p => allowed f z j k b (rank p.w) (earlier p.h (rank p.w)) p.old)

def test51 (f : Nat → Nat) (z j : Nat) (t : Template) : Bool :=
  let b := B (f j)
  let d := D (f j)
  let y := prepare f z
  decide (K (f j) = t.k ∧ 0 < d ∧ d ≤ 30*65536) &&
  allowed f z j t.k b 1 0 0 && allowed f z j t.k b 1 6 1 &&
  t.cs.all (fitsBack f z j t.k b) &&
  decide (((t.cs.map (Chain.fill y)).map (Chain.fee d)).sum <
    t.g*R*(d-frontCost (need d (D (y 0)) (D (y 1)))))

variable {P : Nat → Nat → Nat → Prop} {f : Nat → Nat} {z j k b t l i g : Nat}

theorem applyChain51 {a : Chain} (adv : Advance P) (prev : ∀ h < j, Valid P (f h))
    (wire : a.wire k = true) (pass : fitsBack f z j k b a = true) :
    FitsChain P k b g (a.fill (prepare f z)) := by
  simp only [Chain.wire,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at wire
  simp only [fitsBack,Bool.and_eq_true,List.all_eq_true] at pass
  obtain ⟨hw,hp⟩ := apply_allowed adv prev pass.1
  unfold Chain.fill
  constructor
  · intro he
    have hlen := congrArg ranks he
    rw [ranks_fill,ranks] at hlen
    exact Nat.ne_of_gt wire.1.1.1 hlen
  · exact apart_sep _ wire.1.2
  · rw [ranks_fill]; exact wire.1.1.1
  · rw [ranks_fill]; exact wire.1.1.2
  · rw [top_fill,ranks_fill]; exact hw
  · rw [top_fill,ranks_fill]; exact hp
  · intro p h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    have e := wire.2 u hu
    simp only [Packet.wire,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,h₉⟩ := e
    obtain ⟨hc,hv⟩ := apply_allowed adv prev (pass.2 u hu)
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₉,h₇,h₈,hc,hv⟩

theorem apply51 {s : Template} (adv : Advance P) (law : Law51 P)
    (prev : ∀ h < j, Valid P (f h))
    (wire : s.wire = true) (pass : test51 f z j s = true) : Valid P (f j) := by
  have hcover := cover_filled (prepare f z) wire
  simp only [Template.wire,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at wire
  simp only [test51,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨hk,hl,hr⟩,hx⟩,hy⟩,hc⟩,hv⟩ := pass
  obtain ⟨⟨⟨ha,hb,hg⟩,he⟩,_⟩ := wire
  obtain ⟨_,hx'⟩ := apply_allowed adv prev hx
  obtain ⟨ht,hy'⟩ := apply_allowed adv prev hy
  unfold Valid
  rw [hk]
  refine law _ _ _ s.g _ _ (s.cs.map (Chain.fill (prepare f z)))
    ⟨ha,hb,hl,hr,hg,ht,hx',hy',?_,hcover,hv⟩
  · intro a h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact applyChain51 adv prev (he w hw) (hc w hw)


def runTest (A : Sprout.Book) (j : Nat) : Bool :=
  let z := A.ref j
  decide (z%256 < A.nt) && test51 A.f z j (A.shapes (z%256))


structure Checks (A : Sprout.Book) (old : Nat → Nat) (n : Nat) : Prop where
  shapes : Lite.pack A.wire 0 A.nt = true
  anchors : Lite.pack (A.anchor old n) 0 A.initial = true
  proofs : Lite.pack (runTest A) A.initial A.size = true
  pos : 0 < A.initial + A.size

/-- An initial segment supplied directly by the preceding table does
not need a second copy of its anchor references. -/
theorem deriveDirect {A : Sprout.Book}
    (shapes : Lite.pack A.wire 0 A.nt = true)
    (proofs : Lite.pack (runTest A) A.initial A.size = true)
    (adv : Advance P) (law : Law51 P)
    (initial : ∀ i < A.initial, Valid P (A.f i))
    (hj : j < A.initial+A.size) : Valid P (A.f j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < A.initial
    · exact initial j h
    · have e := Lite.in_pack proofs (Nat.le_of_not_gt h) hj
      simp only [runTest,Bool.and_eq_true,decide_eq_true_eq] at e
      exact apply51 adv law (fun i hi => ih i hi (by omega))
        (Lite.in_pack shapes (Nat.zero_le _) (by rw [Nat.zero_add]; exact e.1)) e.2

theorem derive {A : Sprout.Book} {old : Nat → Nat} {n : Nat}
    (r : Checks A old n) (adv : Advance P) (law : Law51 P)
    (initial : ∀ i ≤ n, Valid P (old i))
    (hj : j < A.initial+A.size) : Valid P (A.f j) := by
  refine deriveDirect (A:=A) r.shapes r.proofs adv law ?_ hj
  intro i hi
  have e := Lite.in_pack r.anchors (Nat.zero_le i) (by omega)
  simp only [Sprout.Book.anchor,decide_eq_true_eq] at e
  unfold Valid
  rw [e.2.1,e.2.2.1,e.2.2.2]
  exact initial _ e.1

#print axioms deriveDirect
#print axioms derive
end CollatzLocal.Narrow.DensityRoute.Port.IceBud
end
