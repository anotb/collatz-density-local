module

public import D37WsevenCombine
public import D37WsevenGrid

/-! Check a monotone price list at stride four. Every intervening
location inherits its own width price from the preceding endpoint. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Joint
open ActiveEnergy
open Cascade (Train bead Path tag due highTouch rootOK massBill grant)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def car (ticket i : ℕ) := (ticket >>> (56+9*i)) % 512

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


variable {table size : ℕ}

theorem route_sound (hB : Claim) (hs : ∀ j < size, Tested (bead table j)) (ticket i : ℕ) :
    (route table size ticket i).sound := by
  induction i with
  | zero =>
    unfold Train.sound
    simp only [route,decide_eq_true_eq]
    exact fun h => segment hB (hs _ h)
  | succ i ih =>
    unfold Train.sound
    rw [route]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨ho,hj,he,hl⟩
    have h := ih ho
    rw [← he] at h
    exact prepend hB (hs _ hj) h hl

def lookup (t m : ℕ) := tag t (m/4)
def offer (t m : ℕ) := tag t (min (m/4) 181)

def acceptable (table size X w t i ticket : ℕ) : Bool :=
  let b := tag t i
  if ticket = 0 then decide ((i = 0 ∧ 2^48 ≤ b) ∨ (0 < i ∧ tag t (i-1) ≤ b))
  else
    let u := route table size ticket ((ticket >>> 48) % 256)
    let z := ticket % 2^48
    u.ok && decide (2 ≤ i ∧ u.m=4*i ∧ u.n=4*i+w ∧ u.h ≤ 3360 ∧ rootOK u.e z ∧
      due X (4*i) (min 240 (4*i-1)) u.r z (lookup t) ≤ b * 2^48)

def listOK (table size X w t : ℕ) (tickets : ℕ → ℕ) (i : ℕ) : Prop :=
  acceptable table size X w t i (tickets i) = true

instance (table size X w t : ℕ) (tickets : ℕ → ℕ) (i : ℕ) :
    Decidable (listOK table size X w t tickets i) := by unfold listOK; infer_instance

theorem every_price {X t w : ℕ} (hB : Claim) (hs : ∀ j < size, Tested (bead table j))
    (he : highTouch 1 3360 = X) (hc : Relax.Account.Clean X 3361)
    (tickets : ℕ → ℕ) (h : ∀ i < 182, listOK table size X w t tickets i)
    (i : ℕ) (hi : i < 182) : V (4*i+w) w ≤ massBill (tag t i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have good := h i hi
    rw [listOK,acceptable] at good
    by_cases hl : tickets i = 0
    · simp only [hl,ite_true,decide_eq_true_eq] at good
      rcases good with ⟨_,hb⟩|⟨hip,hb⟩
      · refine (V_le_one _ _).trans ?_
        rw [massBill, le_div_iff₀ (by positivity), one_mul]
        exact_mod_cast hb
      have hi' : i-1 < i := by omega
      refine (donor (by omega : 4*(i-1) ≤ 4*i) le_rfl).trans ?_
      exact (ih (i-1) hi' (hi'.trans hi)).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity))
    let u := route table size (tickets i) ((tickets i >>> 48) % 256)
    let z := tickets i % 2^48
    simp only [hl,ite_false,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨hok,hil,hm,hn,hh,hz,hb⟩ := good
    have p : Path 1 (4*i) (4*i+w) u.l u.h u.e u.r := by
      have ht : Path 1 u.m u.n u.l u.h u.e u.r := route_sound hB hs _ _ hok
      rw [show u.m = 4*i from hm,show u.n=4*i+w from hn] at ht
      exact ht
    refine grant (J:=3360) (K:=min 240 (4*i-1)) (Z:=z) (by decide) hh (by decide)
      he hc (by omega) (by omega) (by omega) (lookup t) ?_ p hz hb
    intro d hd _
    let r := (4*i-d)/4
    have hr : r < i := by unfold r; omega
    have hu : 4*r ≤ 4*i-d := by unfold r; omega
    exact (donor hu (le_refl w)).trans (ih r hr (hr.trans hi))

theorem height_price {X t w : ℕ} (hB : Claim) (hs : ∀ j < size, Tested (bead table j))
    (he : highTouch 1 3360 = X) (hc : Relax.Account.Clean X 3361)
    (tickets : ℕ → ℕ) (h : ∀ i < 182, listOK table size X w t tickets i)
    {y d : ℕ} (hd : d ≤ w) : V (y+d) d ≤ massBill (offer t y) :=
  (donor (show 4*min (y/4) 181 ≤ y by omega) hd).trans
    (every_price hB hs he hc tickets h (min (y/4) 181) (by omega))

#print axioms route_sound
#print axioms every_price
#print axioms height_price

end CollatzLocal.Narrow.DensityRoute.Port.Variation.Joint
end
