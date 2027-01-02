module
public import D37DeltaIcePetalForm

/-! An existing clearance label still sets the rank and spacing. A packet
can now use either the old angular bound or the bound for a second number
of mobile marks at that same clearance. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanPetal
open Flower
open Graph (R width)
open IceLine (frontCost)
open BloomMasks (rank clearance supported)
open IceFlower (earlier need fitsBack test51 runTest)
open Lite (K B D Valid Advance)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def Cap (v : Nat) : Nat :=
  if v=13 ∨ v=14 then 15 else if v=15 then 16 else v

def Cap16 (v : Nat) : Nat :=
  if v=13 then 15 else if v=14 ∨ v=15 then 16 else v

def Angle (M : Nat → Nat) (m v c : Nat) : Prop :=
  Petal.Angle m v c ∨ Petal.Angle m (M v) c

instance (M : Nat → Nat) (m v c : Nat) : Decidable (Angle M m v c) := by
  unfold Angle
  infer_instance

variable {M : Nat → Nat}

def packetWire (M : Nat → Nat) (k : Nat) (p : Packet) : Bool :=
  decide (p.f < p.h ∧ supported p.v ∧ supported p.w ∧ clearance p.w ≤ p.f ∧
    Angle M (p.h-p.f) p.v p.s.c ∧ Angle M (p.h-p.f) p.w p.s.d ∧
    rank p.w ≤ k ∧ p.h-p.f ≤ p.s.width) && p.s.ok

def chainWire (M : Nat → Nat) (k : Nat) (a : Chain) : Bool :=
  decide (0 < ranks a.ps ∧ ranks a.ps ≤ k) && apart (width k) a.ps &&
    a.ps.all (packetWire M k)

def wire (M : Nat → Nat) (t : Template) : Bool :=
  decide (0 < t.k ∧ t.k ≤ 37 ∧ 0 < t.g) &&
    t.cs.all (chainWire M t.k) && cover (width t.k) t.g t.cs 64 t.cuts

theorem covers {t : Template} (y : Nat → Nat) (h : wire M t = true)
    (i : Nat) (hi : i < width t.k-64) :
    t.g ≤ ((t.cs.map (Chain.fill y)).map (Chain.hit (width t.k) i)).sum := by
  simp only [wire,Bool.and_eq_true] at h
  exact cover_ok y h.2 (by omega)

structure FitsPacket (M : Nat → Nat) (P : Nat → Nat → Nat → Prop) (k b g : Nat) (p : Packet) : Prop where
  len : p.f < p.h
  mobile : supported p.v
  alone : supported p.w
  room : clearance p.w ≤ p.f
  angle : Angle M (p.h-p.f) p.v p.s.c
  angle' : Angle M (p.h-p.f) p.w p.s.d
  ready : p.s.ok = true
  solo : rank p.w ≤ k
  fits : p.h-p.f ≤ p.s.width
  clock : earlier p.h (rank p.w) ≤ b
  prior : P (k-rank p.w) (b-earlier p.h (rank p.w)) p.old

structure FitsChain (M : Nat → Nat) (P : Nat → Nat → Nat → Prop) (k b g : Nat) (a : Chain) : Prop where
  ne : a.ps ≠ []
  sep : separated (width k) a.ps
  pos : 0 < ranks a.ps
  rank : ranks a.ps ≤ k
  clock : earlier (top a.ps) (ranks a.ps) ≤ b
  prior : P (k-ranks a.ps) (b-earlier (top a.ps) (ranks a.ps)) a.old
  each : ∀ p ∈ a.ps, FitsPacket M P k b g p

structure Good51 (M : Nat → Nat) (P : Nat → Nat → Nat → Prop) (k b d g x y : Nat) (cs : List Chain) : Prop where
  pos : 0 < k
  limit : k ≤ 37
  dlo : 0 < d
  dhi : d ≤ 30*65536
  below : 0 < g
  time : 6 ≤ b
  correction : P (k-1) b x
  upper : P (k-1) (b-6) y
  each : ∀ a ∈ cs, FitsChain M P k b g a
  cover : ∀ i < width k - 64, g ≤ (cs.map (Chain.hit (width k) i)).sum
  bill : (cs.map (Chain.fee d)).sum < g*R*(d-frontCost (need d x y))

def Law51 (M : Nat → Nat) (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ (k b d g x y : Nat) (cs : List Chain), Good51 M P k b d g x y cs → P k b d

variable {P : Nat → Nat → Nat → Prop} {f : Nat → Nat} {z j k b t l i g : Nat}

theorem applyChain51 {a : Chain} (adv : Advance P) (prev : ∀ h < j, Valid P (f h))
    (wire : chainWire M k a = true) (pass : fitsBack f z j k b a = true) :
    FitsChain M P k b g (a.fill (prepare f z)) := by
  simp only [chainWire,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at wire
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
    simp only [packetWire,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,h₉⟩ := e
    obtain ⟨hc,hv⟩ := apply_allowed adv prev (pass.2 u hu)
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₉,h₇,h₈,hc,hv⟩

theorem apply51 {s : Template} (adv : Advance P) (law : Law51 M P)
    (prev : ∀ h < j, Valid P (f h))
    (hw : wire M s = true) (pass : test51 f z j s = true) : Valid P (f j) := by
  have hcover := covers (prepare f z) hw
  simp only [wire,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hw
  simp only [test51,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨hk,hl,hr⟩,hx⟩,hy⟩,hc⟩,hv⟩ := pass
  obtain ⟨⟨⟨ha,hb,hg⟩,he⟩,_⟩ := hw
  obtain ⟨_,hx'⟩ := apply_allowed adv prev hx
  obtain ⟨ht,hy'⟩ := apply_allowed adv prev hy
  unfold Valid
  rw [hk]
  refine law _ _ _ s.g _ _ (s.cs.map (Chain.fill (prepare f z)))
    ⟨ha,hb,hl,hr,hg,ht,hx',hy',?_,hcover,hv⟩
  · intro a h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact applyChain51 adv prev (he w hw) (hc w hw)


structure Checks (M : Nat → Nat) (A : Book) (old : Nat → Nat) (n count : Nat) : Prop where
  shapes : Lite.pack (fun i => wire M (A.shapes i)) 0 A.nt = true
  anchors : Lite.pack (A.anchor old n) 0 A.initial = true
  proofs : Lite.pack (runTest A) A.initial count = true

theorem derive {A : Book} {old : Nat → Nat} {n count : Nat}
    (r : Checks M A old n count) (adv : Advance P) (law : Law51 M P)
    (initial : ∀ i ≤ n, Valid P (old i))
    (hj : j < A.initial+count) : Valid P (A.f j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < A.initial
    · have e := Lite.in_pack r.anchors (Nat.zero_le j) (by omega)
      simp only [Book.anchor,decide_eq_true_eq] at e
      unfold Valid
      rw [e.2.1,e.2.2.1,e.2.2.2]
      exact initial _ e.1
    · have e := Lite.in_pack r.proofs (Nat.le_of_not_gt h) hj
      simp only [runTest,Bool.and_eq_true,decide_eq_true_eq] at e
      exact apply51 adv law (fun i hi => ih i hi (by omega))
        (Lite.in_pack r.shapes (Nat.zero_le _) (by rw [Nat.zero_add]; exact e.1)) e.2

#print axioms derive
end CollatzLocal.Narrow.DensityRoute.Port.SpanPetal
end
