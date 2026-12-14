module

public import Level.Count.Power.PowerGuardRow

/-!
# Checked checkpoints of common real-angle rows

The packed table may omit any subset of rows. On the other rows it
supplies two coordinates and an accumulated charge for each count.
The verifier recomputes each supplied row from the preceding one.
Lifts with the same reduced numerator then reuse this common prefix.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard
open Five.Baby (Point origin)
open PowerLocal ArcInteger

structure Bank where
  l : ℕ
  d : ℕ
  limit : ℕ
  packed : ℕ → ℕ

namespace Bank

structure Slot where
  p : Point
  loss : ℕ

def blank : Slot := ⟨origin,0⟩

def read (T : Bank) (t j : ℕ) : Slot :=
  let w := Orbit.atNat T.packed t >>> (136 * j)
  let x := ((w % 2 ^ 42 : ℕ) : ℤ) - 2 ^ 41
  let y := (((w >>> 42) % 2 ^ 42 : ℕ) : ℤ) - 2 ^ 41
  ⟨disk x y, (w >>> 84) % 2 ^ 52⟩

def update (d t r : ℕ) (f : ℕ → Slot) (j : ℕ) : Slot :=
  let a := if j ≤ t then Orbit.atNat f j else blank
  let b := if j = 0 then blank else Orbit.atNat f (j-1)
  let p := advance a.p b.p (Seed.root (r * 3 ^ (j-1)) (d * 2^(t+1)))
  let q := (4 * R48 + b.p.b * wobble d t (j-1)) / (2 * R48) + 1
  ⟨p,a.loss + q⟩

def fast (T : Bank) : ℕ → ℕ → ℕ → Slot
  | 0 => fun _ j => ⟨if j = 0 then ⟨P,0,P⟩ else origin,0⟩
  | t+1 => fun r j =>
    if r = T.l ∧ t < T.limit ∧ Orbit.atNat T.packed (t+1) ≠ 0 then T.read (t+1) j
    else update T.d t r (Orbit.atNat (fast T t) (r % (T.d * 2^t))) j

def due (T : Bank) (t j : ℕ) : Slot :=
  update T.d t T.l (Orbit.atNat (T.fast t) (T.l % (T.d * 2^t))) j

def Match (T : Bank) (t j : ℕ) : Prop :=
  (T.read (t+1) j).p.x = (T.due t j).p.x ∧
  (T.read (t+1) j).p.y = (T.due t j).p.y ∧
  (T.read (t+1) j).loss = (T.due t j).loss

instance (T : Bank) (t j : ℕ) : Decidable (T.Match t j) := by unfold Match; infer_instance

def test (T : Bank) (t : ℕ) : Bool :=
  if Orbit.atNat T.packed (t+1) = 0 then true else
  Five.Swap.checkRange (fun j => decide (T.Match t j)) 0 (t+2)

def Ready (T : Bank) : Prop := Orbit.Covers T.test 0 T.limit

def cell (T : Bank) (u b n j : ℕ) : Slot :=
  Orbit.atNat (Orbit.atNat (T.fast n) ((T.l + T.d * b * 2^u) % (T.d * 2^n))) j

def bill (T : Bank) (u b n : ℕ) (w v : ℕ → ℕ) : ℕ :=
  tally (fun j => (T.cell u b n j).p.b * v j + (T.cell u b n j).loss * w j) (n+1)

variable {T : Bank} {t j : ℕ}

theorem Match.eq (h : T.Match t j) : T.read (t+1) j = T.due t j := by
  obtain ⟨hx,hy,hz⟩ := h
  exact congrArg₂ Slot.mk (congrArg₂ disk hx hy) hz

theorem Ready.next (h : T.Ready) (r : ℕ) (hj : j ≤ t + 1) :
    T.fast (t+1) r j =
      update T.d t r (Orbit.atNat (T.fast t) (r % (T.d * 2^t))) j := by
  simp only [fast]
  split
  next hh =>
    obtain ⟨rfl,ht,hp⟩ := hh
    have he := h t (Nat.zero_le _) ht
    rw [test,ite_eq_right hp] at he
    exact Match.eq (of_decide_eq_true (Five.Swap.checkRange_sound he (Nat.zero_le j) (by omega)))
  rfl

theorem Ready.correct (h : T.Ready) (t r j : ℕ) (hj : j ≤ t) :
    T.fast t r j = ⟨Packet.evolve T.d t r j,Packet.collect T.d t r j⟩ := by
  induction t generalizing r j with
  | zero => rfl
  | succ t ih =>
    have ha :
        (if j ≤ t then T.fast t (r % (T.d * 2^t)) j else blank) =
        ⟨if j ≤ t then Packet.evolve T.d t (r % (T.d * 2^t)) j else origin,
         if j ≤ t then Packet.collect T.d t (r % (T.d * 2^t)) j else 0⟩ := by
      split
      next h₁ => exact ih _ _ h₁
      rfl
    have hb :
        (if j = 0 then blank else T.fast t (r % (T.d * 2^t)) (j-1)) =
        ⟨if j = 0 then origin else Packet.evolve T.d t (r % (T.d * 2^t)) (j-1),
         if j = 0 then 0 else Packet.collect T.d t (r % (T.d * 2^t)) (j-1)⟩ := by
      split
      · rfl
      exact ih _ _ (by omega)
    rw [h.next r hj]
    simp only [update,Orbit.atNat_eq,Packet.evolve,Packet.collect,ha,hb]

theorem Ready.cell_eq (h : T.Ready) (u b n j : ℕ) (hj : j ≤ n) :
    T.cell u b n j =
      ⟨(Packet.mk u b T.l T.d).row n j,(Packet.mk u b T.l T.d).loss n j⟩ := by
  simp only [cell,Packet.row,Packet.loss,Packet.index,Orbit.atNat_eq]
  exact h.correct _ _ _ hj

theorem Ready.bill_eq (h : T.Ready) (u b n : ℕ) (w v : ℕ → ℕ) :
    T.bill u b n w v = (Packet.mk u b T.l T.d).bill n w v := by
  rw [bill,Packet.bill,tally_eq,tally_eq]
  exact Finset.sum_congr rfl fun j hj => by rw [h.cell_eq _ _ _ _ (Finset.mem_range_succ_iff.mp hj)]

end Bank
end CollatzLocal.Narrow.PowerGuard
end
