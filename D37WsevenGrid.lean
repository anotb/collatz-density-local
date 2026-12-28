module

public import D37WsevenBill

/-! Check a monotone price list at stride sixteen. Every intervening
location inherits its own width price from the preceding endpoint. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Cascade
open ActiveEnergy

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Train where
  ok : Bool
  m : ℕ
  n : ℕ
  l : ℕ
  h : ℕ
  e : ℕ
  r : ℕ

def car (ticket i : ℕ) := (ticket >>> (56+8*i)) % 256

def route (table size ticket : ℕ) : ℕ → Train
  | 0 =>
    let j := car ticket 0
    let a := bead table j
    ⟨decide (j < size),a.m,a.n,a.H,a.H,a.e^2,a.b⟩
  | i+1 =>
    let t := route table size ticket i
    let j := car ticket (i+1)
    let a := bead table j
    ⟨t.ok && decide (j < size ∧ a.n=t.m ∧ a.H ≤ t.l),
      a.m,t.n,a.H,t.h,a.e^2+t.e,a.b+t.r⟩

def Train.sound (t : Train) : Prop := t.ok = true → Path 1 t.m t.n t.l t.h t.e t.r

variable {table size : ℕ}

theorem route_sound (hs : ∀ j < size, Good (bead table j)) (ticket i : ℕ) :
    (route table size ticket i).sound := by
  induction i with
  | zero =>
    unfold Train.sound
    simp only [route,decide_eq_true_eq]
    exact fun h => atom_path (hs _ h)
  | succ i ih =>
    unfold Train.sound
    rw [route]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨ho,hj,he,hl⟩
    have h := ih ho
    rw [← he] at h
    exact Path.cons (hs _ hj) h hl

def tag (t i : ℕ) : ℕ := (t >>> (49*i)) % 2^49
def lookup (t m : ℕ) := tag t (m/16)

def acceptable (table size X w t i ticket : ℕ) : Bool :=
  let b := tag t i
  if i < 25 then decide (renewed (16*i) w ≤ b)
  else
    let u := route table size ticket ((ticket >>> 48) % 256)
    let z := ticket % 2^48
    u.ok && decide (u.m=16*i ∧ u.n=16*i+w ∧ u.h ≤ 3360 ∧ rootOK u.e z ∧
      due X (16*i) 240 u.r z (lookup t) ≤ b * 2^48)

def listOK (table size X w t : ℕ) (tickets : ℕ → ℕ) (i : ℕ) : Prop :=
  acceptable table size X w t i (tickets i) = true

instance (table size X w t : ℕ) (tickets : ℕ → ℕ) (i : ℕ) :
    Decidable (listOK table size X w t tickets i) := by unfold listOK; infer_instance

theorem every_price {X t w : ℕ} (hs : ∀ j < size, Good (bead table j))
    (he : highTouch 1 3360 = X) (hc : Relax.Account.Clean X 3361)
    (tickets : ℕ → ℕ) (h : ∀ i < 106, listOK table size X w t tickets i)
    (i : ℕ) (hi : i < 106) : V (16*i+w) w ≤ massBill (tag t i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have good := h i hi
    rw [listOK,acceptable] at good
    by_cases hl : i < 25
    · simp only [hl,ite_true,decide_eq_true_eq] at good
      exact (renewal_price _ _).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr good) (by positivity))
    let u := route table size (tickets i) ((tickets i >>> 48) % 256)
    let z := tickets i % 2^48
    simp only [hl,ite_false,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨hok,hm,hn,hh,hz,hb⟩ := good
    have p : Path 1 (16*i) (16*i+w) u.l u.h u.e u.r := by
      have ht : Path 1 u.m u.n u.l u.h u.e u.r := route_sound hs _ _ hok
      rw [show u.m = 16*i from hm,show u.n=16*i+w from hn] at ht
      exact ht
    refine grant (J:=3360) (K:=240) (Z:=z) (by decide) hh (by decide)
      he hc (by decide) (by omega) (by decide) (lookup t) ?_ p hz hb
    intro d hd _
    let r := (16*i-d)/16
    have hr : r < i := by unfold r; omega
    have hu : 16*r ≤ 16*i-d := by unfold r; omega
    exact (donor hu (le_refl w)).trans (ih r hr (hr.trans hi))

theorem height_price {X t w : ℕ} (hs : ∀ j < size, Good (bead table j))
    (he : highTouch 1 3360 = X) (hc : Relax.Account.Clean X 3361)
    (tickets : ℕ → ℕ) (h : ∀ i < 106, listOK table size X w t tickets i)
    {y d : ℕ} (hy : y < 1696) (hd : d ≤ w) : V (y+d) d ≤ massBill (lookup t y) :=
  (donor (show 16*(y/16) ≤ y by omega) hd).trans
    (every_price hs he hc tickets h _ (by omega))

#print axioms route_sound
#print axioms every_price
#print axioms height_price

end CollatzLocal.Narrow.DensityRoute.Port.Variation.Cascade
end
