module

public import Level.Count.Power.PowerLocalCheck

/-!
# A shared prefix for interval certificates

An angle numerator is reduced modulo the period of each preceding
binary step. Consequently all lifts over the same real interval use
the same rows until the first differing bit. Residual charges are
accumulated by count so that changing a price never changes a row.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard
open Finset
open Five.Baby (Point Inside origin coord)
open PowerLocal ArcInteger CollatzPosDens

def P : ℕ := 1000000000000

structure Packet where
  u : ℕ
  b : ℕ
  l : ℕ
  d : ℕ

namespace Packet

def evolve (d : ℕ) : ℕ → ℕ → ℕ → Point
  | 0 => fun _ j => if j = 0 then ⟨P,0,P⟩ else origin
  | t+1 => fun r j =>
    let f := Orbit.atNat (evolve d t) (r % (d * 2^t))
    advance (if j ≤ t then Orbit.atNat f j else origin)
      (if j = 0 then origin else Orbit.atNat f (j-1))
      (Seed.root (r * 3 ^ (j-1)) (d * 2^(t+1)))

def collect (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0 => fun _ _ => 0
  | t+1 => fun r j =>
    let f := Orbit.atNat (evolve d t) (r % (d * 2^t))
    let q := Orbit.atNat (collect d t) (r % (d * 2^t))
    let b := if j = 0 then origin else Orbit.atNat f (j-1)
    (if j ≤ t then Orbit.atNat q j else 0) +
      ((4 * R48 + b.b * wobble d t (j-1)) / (2 * R48) + 1)

def index (F : Packet) : ℕ := F.l + F.d * F.b * 2 ^ F.u

def row (F : Packet) (t j : ℕ) : Point :=
  Orbit.atNat (Orbit.atNat (evolve F.d t) (F.index % (F.d * 2^t))) j

def loss (F : Packet) (t j : ℕ) : ℕ :=
  Orbit.atNat (Orbit.atNat (collect F.d t) (F.index % (F.d * 2^t))) j

def rot (F : Packet) (t j : ℕ) : Point :=
  Seed.root (F.index * 3 ^ j) (F.d * 2^(t+1))

def charge (F : Packet) (t j : ℕ) : ℕ :=
  (4 * R48 + (right F.row t j).b * wobble F.d t (j-1)) / (2 * R48) + 1

def bill (F : Packet) (n : ℕ) (w v : ℕ → ℕ) : ℕ :=
  tally (fun j => (F.row n j).b * v j + F.loss n j * w j) (n+1)

private theorem phase_mod (x m n : ℕ) : Seed.root ((x % n) * m) n = Seed.root (x * m) n := by
  rcases eq_zero_or_pos n with rfl | hn
  · rw [Nat.mod_zero]
  have he : x * m * 65536 = x % n * m * 65536 + n * (65536 * (x / n * m)) := by
    calc
      _ = (x % n + n * (x / n)) * m * 65536 := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [Seed.root,Seed.root,he,Nat.add_mul_div_left _ _ hn,
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

private theorem nested (x d t : ℕ) :
    x % (d * 2 ^ (t+1)) % (d * 2 ^ t) = x % (d * 2 ^ t) :=
  Nat.mod_mod_of_dvd _ (Nat.mul_dvd_mul_left d (pow_dvd_pow _ (Nat.le_succ _)))

theorem row_eq (F : Packet) (t j : ℕ) :
    F.row (t+1) j = advance (left F.row t j) (right F.row t j) (F.rot t (j-1)) := by
  simp only [row,Orbit.atNat_eq,evolve,nested,phase_mod,left,right,rot]

theorem row_ok (F : Packet) (t j : ℕ) : Valid (F.row t j) := by
  cases t with
  | zero =>
    simp only [row,Orbit.atNat_eq,evolve]
    split
    · exact (by decide +kernel : Valid ⟨P,0,P⟩)
    exact valid_origin
  | succ t =>
    rw [row_eq,advance]
    exact disk_ok _ _

theorem paid (F : Packet) (t j : ℕ) :
    Paid R48 (left F.row t j) (right F.row t j) (F.rot t (j-1))
      (F.row (t+1) j) (wobble F.d t (j-1)) (F.charge t j) := by
  rw [row_eq]
  refine Or.inr ⟨advance_ok _ _ _,?_⟩
  rw [mul_comm (2 * R48)]
  exact ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2 * R48)).mp (Nat.lt_succ_self _)).le

theorem loss_eq (F : Packet) (t j : ℕ) :
    F.loss (t+1) j = (if j ≤ t then F.loss t j else 0) + F.charge t j := by
  simp only [loss,Orbit.atNat_eq,collect,nested,charge,right,row]

theorem loss_sum (F : Packet) (n : ℕ) (w : ℕ → ℕ) :
    (∑ j ∈ range (n+1), F.loss n j * w j) =
      ∑ t ∈ range n, ∑ j ∈ range (t+2), F.charge t j * w j := by
  induction n with
  | zero => simp [loss,Orbit.atNat_eq,collect]
  | succ t ih =>
    have he : (∑ j ∈ range (t+2), (if j ≤ t then F.loss t j else 0) * w j) =
        ∑ j ∈ range (t+1), F.loss t j * w j := by
      rw [sum_range_succ,ite_eq_right (by omega : ¬ t+1 ≤ t),zero_mul,add_zero]
      exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range_succ_iff.mp hj)]
    simp only [loss_eq,add_mul,sum_add_distrib]
    rw [he,ih,← sum_range_succ]

theorem bill_eq (F : Packet) (n : ℕ) (w v : ℕ → ℕ) :
    F.bill n w v = (∑ j ∈ range (n+1), (F.row n j).b * v j) +
      ∑ t ∈ range n, ∑ j ∈ range (t+2), F.charge t j * w j := by
  rw [bill,tally_eq,sum_add_distrib,loss_sum]

end Packet
end CollatzLocal.Narrow.PowerGuard
end
