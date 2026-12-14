module

public import Level.Count.Power.PowerPathLoss

/-!
# A single certified trajectory for each small odd numerator

One lift of the initial value at the largest conductor projects to
every smaller conductor. Each packed row cuts the recursion into
short segments. Its two coordinates must agree with the values
computed from the preceding segment.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerPath
open Five.Baby (Point Inside origin coord)
open PowerLocal ArcInteger CollatzPosDens

structure Chain where
  x : ℕ
  stride : ℕ
  packed : ℕ → ℕ

namespace Chain

def lift (T : Chain) (t : ℕ) : ℕ := T.x * 2 ^ t

def load (T : Chain) (t d : ℕ) : Point :=
  let w := (Orbit.atNat T.packed (t / T.stride) >>> (84 * (d-1))) % 2 ^ 84
  if w = 0 then origin else
  ⟨((w % 2 ^ 42 : ℕ) : ℤ) - 2 ^ 41, (((w >>> 42) % 2 ^ 42 : ℕ) : ℤ) - 2 ^ 41,0⟩

def step (T : Chain) (t d : ℕ) (f : ℕ → Point) : Point :=
  update (Orbit.atNat f d) (Orbit.atNat f (d-1)) (Seed.root (T.lift t) (3 ^ d))

def row (T : Chain) : Row
  | 0 => fun d => if d = 0 then ⟨P,0,0⟩ else origin
  | t+1 => fun d =>
    if d = 0 then ⟨P,0,0⟩ else
    if Active d (t + 1) then
      if (t + 1) % T.stride = 0 then T.load (t + 1) d else T.step t d (row T t)
    else origin

def Sync (T : Chain) (t d : ℕ) : Prop :=
  (t + 1) % T.stride ≠ 0 ∨ ¬ Active d (t + 1) ∨
  ((T.load (t + 1) d).x = (T.step t d (T.row t)).x ∧
   (T.load (t + 1) d).y = (T.step t d (T.row t)).y)

def Due (a L q t d : ℕ) : Prop :=
  22 ≤ d ∧ L ≤ t ∧ 9 * (d + q) ≤ 4 * t ∧ 2 ^ (t-L+1) * a ≤ 3 ^ d

instance (T : Chain) (t d : ℕ) : Decidable (T.Sync t d) := by unfold Sync; infer_instance
instance (a L q t d : ℕ) : Decidable (Due a L q t d) := by unfold Due; infer_instance

def Cash (T : Chain) (a L q t d : ℕ) : Prop :=
  ¬ Due a L q t d ∨ Inside (T.row t d).x (T.row t d).y (cap d)

instance (T : Chain) (a L q t d : ℕ) : Decidable (T.Cash a L q t d) := by
  unfold Cash
  infer_instance

def test (T : Chain) (a L D q t : ℕ) : Bool :=
  Five.Swap.checkRange (fun d => decide (T.Sync t d ∧ T.Cash a L q (t + 1) d)) 1 D

structure Valid (T : Chain) (a L U D q : ℕ) : Prop where
  initial : T.lift L % 3 ^ D = a % 3 ^ D
  steps : L + U ≤ 1000
  height : D ≤ 190
  room : Orbit.Covers (fun d => decide (Room d q)) 22 (D+1)
  rows : Orbit.Covers (T.test a L D q) 0 (L+U)

variable {T : Chain} {a L U D q t d : ℕ}

theorem Valid.cell (h : T.Valid a L U D q) (ht : t < L + U) (hd : 0 < d) (hi : d ≤ D) :
    T.Sync t d ∧ T.Cash a L q (t + 1) d :=
  of_decide_eq_true (Five.Swap.checkRange_sound (h.rows t (Nat.zero_le _) ht) hd (by omega))

theorem Sync.value_eq (h : T.Sync t d) (hd : 0 < d) (hc : Active d (t + 1)) :
    value P (T.row (t + 1) d) = value P (T.step t d (T.row t)) := by
  simp only [row,ite_eq_right hd.ne',ite_eq_left hc]
  split
  next he =>
    obtain ⟨hx,hy⟩ := (h.resolve_left (not_not.mpr he)).resolve_left (not_not.mpr hc)
    rw [value,hx,hy,value]
  rfl

theorem Valid.good (h : T.Valid a L U D q) (ht : t ≤ L + U) (hd : d ≤ D) :
    Good d t (T.lift t) (T.row t d) := by
  induction t generalizing d with
  | zero =>
    simp only [row]
    split
    next he => subst d; exact base _ _
    apply inactive
    rw [active_iff,H,pow_zero,mul_one]
    exact not_lt.mpr (one_le_pow₀ (by norm_num))
  | succ t ih =>
    cases d with
    | zero =>
      simp only [row,ite_true]
      exact base _ _
    | succ d =>
      by_cases hc : Active (d+1) (t + 1)
      · have he := (h.cell ht (by omega) hd).1.value_eq (by omega) hc
        have hh := (ih (by omega) hd).transfer (ih (by omega) (by omega : d ≤ D)) hc
          (ht.trans h.steps)
        have hl : T.lift (t + 1) = 2 * T.lift t := by rw [lift,lift,pow_succ]; ring
        rw [Good,he,hl,step,Orbit.atNat_eq,Orbit.atNat_eq,Nat.add_sub_cancel]
        exact hh
      simp only [row,ite_eq_right (Nat.succ_ne_zero _),ite_eq_right hc]
      exact inactive hc _

theorem Valid.landed (h : T.Valid a L U D q) (ht : t ≤ L + U) (hd : d ≤ D)
    (he : Due a L q t d) : ‖Seed.Y d (T.lift t)‖ < C d := by
  have hh := he.1
  have hr : Room d q := of_decide_eq_true (h.room d hh (by omega))
  refine hr.strict (hd.trans h.height) (ht.trans h.steps) he.2.2.1 ?_ (h.good ht hd)
  cases t with
  | zero => unfold Due at he; omega
  | succ t => exact (h.cell ht (by omega) hd).2.resolve_left (not_not.mpr he)

theorem Valid.reduction (h : T.Valid a L U D q) (hd : d ≤ D) (u : ℕ) :
    (T.lift (L+u) : ResidueGroup d) = 2 ^ u * (a : ResidueGroup d) := by
  have he : T.lift L % 3 ^ d = a % 3 ^ d := by
    have hf := congrArg (fun n => n % 3 ^ d) h.initial
    simpa only [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hd)] using hf
  have hx : (T.lift L : ResidueGroup d) = (a : ResidueGroup d) := by
    rw [← ZMod.natCast_mod (T.lift L),he,ZMod.natCast_mod]
  rw [show T.lift (L+u) = 2 ^ u * T.lift L by rw [lift,lift,pow_add]; ring,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hx]

end Chain

def Bound (a L U D q : ℕ) : Prop :=
  ∀ d u : ℕ, 22 ≤ d → d ≤ D → u ≤ U → 9 * (d + q) ≤ 4 * (L + u) →
    2 ^ (u + 1) * a ≤ 3 ^ d → ‖refLawDft d (2 ^ u * (a : ResidueGroup d))‖ < C d

def Family (A L U D q : ℕ) : Prop := ∀ a < A, a % 2 = 1 → a % 3 ≠ 0 → Bound a L U D q

variable {T : Chain} {a L U D q : ℕ}

theorem Chain.Valid.bound (h : T.Valid a L U D q) : Bound a L U D q := by
  intro d u hd hi hu he hb
  have ht : Chain.Due a L q (L+u) d := by
    exact ⟨hd,by omega,he,by rwa [Nat.add_sub_cancel_left]⟩
  have hh := h.landed (by omega : L + u ≤ L + U) hi ht
  rwa [Seed.Y,h.reduction hi,Seed.conjugate,Complex.norm_conj] at hh

theorem Family.strict {A u s : ℕ} (h : Family A L U D q) (hs : 22 ≤ s) (ht : s ≤ D)
    (hu : u ≤ U) (he : 9 * (s + q) ≤ 4 * (L + u)) {z : ℤ}
    (hp : 0 < z) (ha : Odd z) (hz : z < (A : ℤ))
    (hb : 2 ^ (u + 1) * z ≤ (3 : ℤ) ^ s) (hy : IsUnit (z : ResidueGroup s)) :
    ‖refLawDft s (2 ^ u * (z : ResidueGroup s))‖ < C s := by
  let k := z.toNat
  have hk : (k : ℤ) = z := Int.toNat_of_nonneg hp.le
  have ho : k % 2 = 1 := by obtain ⟨m,hm⟩ := ha; omega
  have hn : (k : ResidueGroup s) = (z : ResidueGroup s) := by
    rw [← hk,Int.cast_natCast]
  have hm : k % 3 ≠ 0 := by
    intro hh
    let f := residueReduction (by omega : 1 ≤ s)
    have hy' := hy.map f
    have hz' : f (z : ResidueGroup s) = 0 := by
      rw [← hn,map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hh)
    let : Nontrivial (ResidueGroup 1) := by change Nontrivial (ZMod 3); infer_instance
    exact hy'.ne_zero hz'
  rw [← hn]
  refine h k (by omega) ho hm s u hs ht hu he ?_
  rw [← hk] at hb
  exact_mod_cast hb

end CollatzLocal.Narrow.PowerPath
end
