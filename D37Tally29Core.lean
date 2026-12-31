module
public import D37Slope29
public import D37GraphData

/-! A row with several complementary calendars. The fields called old are
    certified deficits. Calendars store the latest packet first. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Tally29
open Graph (R width)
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
  ps : List Packet
  old : Nat

def top : List Packet → Nat
  | [] => 0
  | p::_ => p.h

def clearance (v : Nat) : Nat :=
  if v = 7 then 64 else if v = 9 then 192 else 612

def lag (h t : Nat) : Nat := (h+64-60*t)/8

def separated : Nat → List Packet → Prop
  | _, [] => True
  | m, p::ps => p.h ≤ m ∧ clearance p.v ≤ p.f ∧ separated (p.f-clearance p.v) ps

def Packet.hit (m i : Nat) (p : Packet) : Nat :=
  if m-p.h ≤ i ∧ i < m-p.f then 1 else 0

def Chain.hit (m i : Nat) (a : Chain) : Nat := (a.ps.map (Packet.hit m i)).sum

def line : Graph.Line :=
  ⟨1359, 4, R + Graph.tolerance, 27648, R, 262144, 83,
   0x1c206eb55e54ded22a455d0c6417500d3f38f9b3dc4f4e3cc0f163bfceeb3b64ec93ae8ead3a84e963a2ce8139e0e6f399ce5f3960e513928e4338f4e3738c4e2b3894e1f3868e153840e0b3818e0137f0df737c8ded37a0de33778dd9374cdcd371cdc136ecdb536b8da73680d983640d8735f8d7435a4d5e3548d4434d4d243444cfb3388cc43280c7330e4beb2ddcaac⟩

theorem line_ok : line.ok = true := by decide +kernel

def high (d x y : Nat) : Nat := (2*(d+1)+1-x-y)/2

def Packet.fee (d : Nat) (p : Packet) : Nat :=
  4 * p.s.p * (Graph.upper (d+1-p.old) - R)

def Chain.fee (d : Nat) (a : Chain) : Nat :=
  1024*R*(d+1-a.old) + (a.ps.map (Packet.fee d)).sum

structure Packet.Good (P : Nat → Nat → Nat → Prop) (k b g : Nat) (p : Packet) : Prop where
  len : p.f < p.h
  mobile : p.v = 7 ∨ p.v = 9
  alone : p.w = p.v ∨ p.w = 10
  room : clearance p.w ≤ p.f
  angle : p.s.c^2*(p.h-p.f+23) ≤ (1024*p.v)^2
  angle' : p.s.d^2*(p.h-p.f+23) ≤ (1024*p.w)^2
  ready : p.s.ok = true
  rate : p.s.g = g
  fits : p.h-p.f ≤ p.s.width
  clock : lag p.h 1 ≤ b
  prior : P (k-1) (b-lag p.h 1) p.old

structure Chain.Good (P : Nat → Nat → Nat → Prop) (k b g : Nat) (a : Chain) : Prop where
  ne : a.ps ≠ []
  sep : separated (width k) a.ps
  rank : a.ps.length ≤ k
  clock : lag (top a.ps) a.ps.length ≤ b
  prior : P (k-a.ps.length) (b-lag (top a.ps) a.ps.length) a.old
  each : ∀ p ∈ a.ps, Packet.Good P k b g p

structure Good (P : Nat → Nat → Nat → Prop) (k b d g x y : Nat) (cs : List Chain) : Prop where
  pos : 0 < k
  limit : k ≤ 37
  dlo : 0 < d
  dhi : d ≤ 30*65536
  below : 0 < g
  above : g < 1024
  time : 8 ≤ b
  correction : P (k-1) b x
  upper : P (k-1) (b-8) y
  count : 2 ≤ cs.length
  each : ∀ a ∈ cs, Chain.Good P k b g a
  cover : ∀ i < width k - 64, (cs.map (Chain.hit (width k) i)).sum = cs.length - 1
  bill : (cs.map (Chain.fee d)).sum < g*(cs.length-1)*R*(d-line.cost (high d x y))

def Law (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ (k b d g x y : Nat) (cs : List Chain), Good P k b d g x y cs → P k b d

#print axioms line_ok
end CollatzLocal.Narrow.DensityRoute.Port.Tally29
end

