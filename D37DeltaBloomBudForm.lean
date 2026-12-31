module
public import D37DeltaBloomPatch
public import D37GraphData
public import D37DeltaNovMasksDefs
public import D37DeltaNovAngleDefs
public import D37LiteReplay

/-! A row with several complementary calendars. The fields called old are
    certified deficits. Calendars store the latest packet first. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bud
open Graph (R)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

structure Packet where
  h : Nat
  f : Nat
  v : Nat
  w : Nat
  s : Slope29.Slope
  old : Nat

structure Chain where
  wt : Nat
  ps : List Packet
  old : Nat

def top : List Packet → Nat
  | [] => 0
  | p::_ => p.h

open BloomMasks (rank clearance supported)
open BloomMasks (Angle)

def ranks : List Packet → Nat
  | [] => 0
  | p::ps => ranks ps + rank p.v

def lag (h t : Nat) : Nat := (h+64-60*t)/8

def separated : Nat → List Packet → Prop
  | _, [] => True
  | m, p::ps => p.h ≤ m ∧ clearance p.v ≤ p.f ∧ separated (p.f-clearance p.v) ps

def Packet.hit (m i : Nat) (p : Packet) : Nat :=
  if m-p.h ≤ i ∧ i < m-p.f then p.s.g else 0

def Chain.hit (m i : Nat) (a : Chain) : Nat := a.wt * (a.ps.map (Packet.hit m i)).sum

open Nov (edge0 edge1 edge2 edge3 edge4)
def localWidth (k : Nat) := (317*(390+13*(k-1))+199)/200+30

def upperCost (w : Nat) :=
  min (edge0.cost w) (min (edge1.cost w) (min (edge2.cost w) (min (edge3.cost w) (edge4.cost w))))

def high (d x y : Nat) : Nat := (2*(d+1)+1-x-y)/2

def Packet.fee (d : Nat) (p : Packet) : Nat :=
  4 * p.s.p * (Graph.upper (d+1-p.old) - R)

def Chain.fee (d : Nat) (a : Chain) : Nat :=
  a.wt * (1024*R*(d+1-a.old) + (a.ps.map (Packet.fee d)).sum)

structure Packet.Good (P : Nat → Nat → Nat → Prop) (k b g : Nat) (p : Packet) : Prop where
  len : p.f < p.h
  mobile : supported p.v
  alone : supported p.w
  room : clearance p.w ≤ p.f
  angle : Angle (p.h-p.f) p.v p.s.c
  angle' : Angle (p.h-p.f) p.w p.s.d
  ready : p.s.ok = true
  solo : rank p.w ≤ k
  fits : p.h-p.f ≤ p.s.width
  clock : lag p.h (rank p.w) ≤ b
  prior : P (k-rank p.w) (b-lag p.h (rank p.w)) p.old

structure Chain.Good (P : Nat → Nat → Nat → Prop) (k b g : Nat) (a : Chain) : Prop where
  ne : a.ps ≠ []
  sep : separated (localWidth k) a.ps
  pos : 0 < ranks a.ps
  rank : ranks a.ps ≤ k
  clock : lag (top a.ps) (ranks a.ps) ≤ b
  prior : P (k-ranks a.ps) (b-lag (top a.ps) (ranks a.ps)) a.old
  each : ∀ p ∈ a.ps, Packet.Good P k b g p

structure Good (P : Nat → Nat → Nat → Prop) (k b d g x y : Nat) (cs : List Chain) : Prop where
  pos : 0 < k
  limit : k ≤ 37
  dlo : 0 < d
  dhi : d ≤ 30*65536
  below : 0 < g
  time : 8 ≤ b
  correction : P (k-1) b x
  upper : P (k-1) (b-8) y
  each : ∀ a ∈ cs, Chain.Good P k b g a
  cover : ∀ i < localWidth k - 64, g ≤ (cs.map (Chain.hit (localWidth k) i)).sum
  bill : (cs.map (Chain.fee d)).sum < g*R*(d-upperCost (high d x y))

def Law (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ (k b d g x y : Nat) (cs : List Chain), Good P k b d g x y cs → P k b d

#print axioms upperCost
end CollatzLocal.Narrow.DensityRoute.Port.Bud
end


/-! Geometry shared by rows with the same width, number of calendars and
    slope. Prior references are replaced before applying the law. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bud
open Graph (R)
open BloomMasks (rank clearance supported)
open BloomMasks (Angle)
open Lite (K B D Valid Advance)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

structure Template where
  k : Nat
  g : Nat
  cs : List Chain
  cuts : List Nat

def Packet.fill (y : Nat → Nat) (p : Packet) : Packet := { p with old := D (y p.old) }
def Chain.fill (y : Nat → Nat) (a : Chain) : Chain :=
  ⟨a.wt, a.ps.map (Packet.fill y),D (y a.old)⟩

def Packet.wire (k : Nat) (p : Packet) : Bool :=
  decide (p.f < p.h ∧ supported p.v ∧ supported p.w ∧ clearance p.w ≤ p.f ∧
    Angle (p.h-p.f) p.v p.s.c ∧ Angle (p.h-p.f) p.w p.s.d ∧
    rank p.w ≤ k ∧ p.h-p.f ≤ p.s.width) && p.s.ok

def apart : Nat → List Packet → Bool
  | _, [] => true
  | m, p::ps => decide (p.h ≤ m ∧ clearance p.v ≤ p.f) && apart (p.f-clearance p.v) ps

def Chain.wire (k : Nat) (a : Chain) : Bool :=
  decide (0 < ranks a.ps ∧ ranks a.ps ≤ k) && apart (localWidth k) a.ps &&
    a.ps.all (Packet.wire k)

def Packet.strip (l u : Nat) (p : Packet) : Nat :=
  if p.f ≤ l ∧ u ≤ p.h then p.s.g else 0

def Chain.strip (l u : Nat) (a : Chain) : Nat :=
  a.wt * (a.ps.map (Packet.strip l u)).sum

def cover (m g : Nat) (cs : List Chain) : Nat → List Nat → Bool
  | l, [] => decide (m ≤ l)
  | l, u::us => decide (g ≤ (cs.map (Chain.strip l u)).sum) && cover m g cs u us

def Template.wire (t : Template) : Bool :=
  decide (0 < t.k ∧ t.k ≤ 37 ∧ 0 < t.g) &&
    t.cs.all (Chain.wire t.k) && cover (localWidth t.k) t.g t.cs 64 t.cuts

variable {m g k : Nat} {p : Packet} {a : Chain} {t : Template} {ps : List Packet}

theorem top_fill (y : Nat → Nat) (ps : List Packet) : top (ps.map (Packet.fill y)) = top ps := by
  cases ps <;> rfl

theorem apart_sep (y : Nat → Nat) (h : apart m ps = true) :
    separated m (ps.map (Packet.fill y)) := by
  induction ps generalizing m with
  | nil => trivial
  | cons p ps ih =>
    simp only [apart,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,ih h.2⟩

theorem ranks_fill (y : Nat → Nat) (ps : List Packet) :
    ranks (ps.map (Packet.fill y)) = ranks ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,ranks,ih]
    rfl

private theorem strips_le (y : Nat → Nat) {i l u : Nat} (hi : l < m-i) (hu : m-i ≤ u)
    (hi' : i < m) (ps : List Packet) :
    (ps.map (Packet.strip l u)).sum ≤ ((ps.map (Packet.fill y)).map (Packet.hit m i)).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    change Packet.strip l u p ≤ Packet.hit m i p
    unfold Packet.hit Packet.strip
    split <;> split <;> omega

private theorem charts_le (y : Nat → Nat) {i l u : Nat} (hi : l < m-i) (hu : m-i ≤ u)
    (hi' : i < m) (cs : List Chain) :
    (cs.map (Chain.strip l u)).sum ≤ ((cs.map (Chain.fill y)).map (Chain.hit m i)).sum := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons a cs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left a.wt (strips_le y hi hu hi' a.ps)) ih

theorem cover_ok (y : Nat → Nat) {i l : Nat} {cs : List Chain} {us : List Nat}
    (h : cover m g cs l us = true) (hi : l < m-i) :
    g ≤ ((cs.map (Chain.fill y)).map (Chain.hit m i)).sum := by
  induction us generalizing l with
  | nil => simp only [cover,decide_eq_true_eq] at h; omega
  | cons u us ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : m-i ≤ u
    · exact Nat.le_trans h.1 (charts_le y hi e (by omega) cs)
    exact ih h.2 (by omega)

theorem cover_filled (y : Nat → Nat) (h : t.wire = true) (i : Nat) (hi : i < localWidth t.k-64) :
    t.g ≤ ((t.cs.map (Chain.fill y)).map (Chain.hit (localWidth t.k) i)).sum := by
  simp only [Template.wire,Bool.and_eq_true] at h
  exact cover_ok y h.2 (by omega)

#print axioms cover_filled
end CollatzLocal.Narrow.DensityRoute.Port.Bud
end


/-! The first records in a table quote checked fine rows. Every later
    record selects a template and one earlier record per price. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bud
open Graph (R)
open BloomMasks (rank clearance supported)
open Lite (K B D Valid Advance)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


def prepare (f : Nat → Nat) (z i : Nat) := f ((z >>> (8+17*i)) % 131072)

def allowed (f : Nat → Nat) (z j k b t l i : Nat) : Bool :=
  let a := prepare f z i
  decide ((z >>> (8+17*i)) % 131072 < j ∧ t ≤ k ∧ l ≤ b ∧
    K a ≤ k-t ∧ B a ≤ (b-l) + 3*(k-t-K a))

def Chain.back (f : Nat → Nat) (z j k b : Nat) (a : Chain) : Bool :=
  allowed f z j k b (ranks a.ps) (lag (top a.ps) (ranks a.ps)) a.old &&
  a.ps.all (fun p => allowed f z j k b (rank p.w) (lag p.h (rank p.w)) p.old)

def Template.test (f : Nat → Nat) (z j : Nat) (t : Template) : Bool :=
  let b := B (f j)
  let d := D (f j)
  let y := prepare f z
  decide (K (f j) = t.k ∧ 0 < d ∧ d ≤ 30*65536) &&
  allowed f z j t.k b 1 0 0 && allowed f z j t.k b 1 8 1 &&
  t.cs.all (Chain.back f z j t.k b) &&
  decide (((t.cs.map (Chain.fill y)).map (Chain.fee d)).sum <
    t.g*R*(d-upperCost (high d (D (y 0)) (D (y 1)))))

variable {P : Nat → Nat → Nat → Prop} {f : Nat → Nat} {z j k b t l i g : Nat}

theorem apply_allowed (adv : Advance P) (prev : ∀ h < j, Valid P (f h))
    (pass : allowed f z j k b t l i = true) :
    l ≤ b ∧ P (k-t) (b-l) (D (prepare f z i)) := by
  simp only [allowed,decide_eq_true_eq] at pass
  exact ⟨pass.2.2.1,adv (prev _ pass.1) pass.2.2.2.1 pass.2.2.2.2 (Nat.le_refl _)⟩

theorem apply_chain {a : Chain} (adv : Advance P) (prev : ∀ h < j, Valid P (f h))
    (wire : a.wire k = true) (pass : a.back f z j k b = true) :
    Chain.Good P k b g (a.fill (prepare f z)) := by
  simp only [Chain.wire,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at wire
  simp only [Chain.back,Bool.and_eq_true,List.all_eq_true] at pass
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

theorem apply_template {s : Template} (adv : Advance P) (law : Law P)
    (prev : ∀ h < j, Valid P (f h))
    (wire : s.wire = true) (pass : s.test f z j = true) : Valid P (f j) := by
  have hcover := cover_filled (prepare f z) wire
  simp only [Template.wire,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at wire
  simp only [Template.test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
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
    exact apply_chain adv prev (he w hw) (hc w hw)

structure Book where
  f : Nat → Nat
  ref : Nat → Nat
  shapes : Nat → Template
  nt : Nat
  initial : Nat

def Book.wire (A : Book) (i : Nat) : Bool := (A.shapes i).wire
def Book.test (A : Book) (j : Nat) : Bool :=
  let z := A.ref j
  decide (z%256 < A.nt) && (A.shapes (z%256)).test A.f z j

def Book.anchor (A : Book) (old : Nat → Nat) (n j : Nat) : Bool :=
  let i := A.ref j
  let y := old i
  decide (i ≤ n ∧ K (A.f j) = K y ∧ B (A.f j) = B y ∧ D (A.f j) = D y)

structure Book.Ready (A : Book) (old : Nat → Nat) (n count : Nat) : Prop where
  shapes : Lite.pack A.wire 0 A.nt = true
  anchors : Lite.pack (A.anchor old n) 0 A.initial = true
  proofs : Lite.pack A.test A.initial count = true

theorem Book.run {A : Book} {old : Nat → Nat} {n count : Nat}
    (r : A.Ready old n count) (adv : Advance P) (law : Law P)
    (initial : ∀ i ≤ n, Valid P (old i))
    (hj : j < A.initial+count) : Valid P (A.f j) := by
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
end CollatzLocal.Narrow.DensityRoute.Port.Bud
end

