module

public import D37ReweightBase
public import D37WsevenPair

/-! Step-two calendar rows with sparse renewals. Each unpaid position
inherits an earlier price, a wider column, or an old checked column. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest.Reweight.Series
open ActiveEnergy
open Cascade (Train bead tag massBill)
open Calendar.Digits
open Calendar.Thin (cell)

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {Q : ℝ} {g : ℕ}

def X : ℕ := state1600.t
theorem clean : Relax.Account.Clean X 1601 := by decide +kernel
def item (j : ℕ) : Atom := bead table j

theorem tests (j : ℕ) (h : j < 583) : Tested (item j) (index central j) := step1600.rows j h

def valid (t : Train) : Prop := t.ok = true → Path t.m t.n t.l t.h t.e t.r

def car (ticket i : ℕ) := (ticket >>> (56+10*i)) % 1024

def route (g ticket : ℕ) : ℕ → Train
  | 0 =>
    let j := car ticket 0
    let a := item j
    ⟨decide (j < 583),a.m,a.n,a.H,a.H,(priceOf a (index central j) g)^2,a.b⟩
  | i+1 =>
    let t := route g ticket i
    let j := car ticket (i+1)
    let a := item j
    ⟨t.ok && decide (j < 583 ∧ a.n=t.m ∧ a.H ≤ t.l),
      a.m,t.n,a.H,t.h,(priceOf a (index central j) g)^2+t.e,a.b+t.r⟩




theorem route_sound (hB : Weighted Q) (hq : Currency Q g) (ticket i : ℕ) :
    valid (route g ticket i) := by
  induction i with
  | zero =>
    unfold valid
    simp only [route,decide_eq_true_eq]
    exact fun h => segment hB hq (tests _ h)
  | succ i ih =>
    unfold valid
    rw [route]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨ho,hj,he,hl⟩
    have h := ih ho
    rw [← he] at h
    exact prepend hB hq (tests _ hj) h hl


def lookup (t m : ℕ) := tag t (m/2)
def offer (t m : ℕ) := tag t (min (m/2) 380)

def acceptable (g w p s t i ticket : ℕ) : Bool :=
  let b := tag t i
  if ticket = 0 then
    decide ((i = 0 ∧ 2^48 ≤ b) ∨ (0 < i ∧
      (tag t (i-1) ≤ b ∨ cell p (2*i) ≤ 1024*b ∨ cell s (2*i) ≤ 1024*b)))
  else
    let u := route g ticket ((ticket >>> 48) % 256)
    let z := ticket % 2^48
    u.ok && decide (4 ≤ i ∧ u.m=2*i ∧ u.n=2*i+w ∧ u.h ≤ 1600 ∧ rootOK u.e z ∧
      due X (2*i) (min 500 (2*i-1)) u.r z (lookup t) ≤ b * 2^48)

def listOK (g w p s t : ℕ) (tickets : ℕ → ℕ) (i : ℕ) : Prop :=
  acceptable g w p s t i (tickets i) = true

instance (g w p s t : ℕ) (tickets : ℕ → ℕ) (i : ℕ) :
    Decidable (listOK g w p s t tickets i) := by unfold listOK; infer_instance

variable {w p s t z : ℕ}

theorem inherit_price {i b : ℕ} (hp : PriceRow w 1691 p) (hl : 0 < i) (hh : i < 381)
    (h : cell p (2*i) ≤ 1024*b) :
    V (2*i+w) w ≤ massBill b := by
  have hs := (hp (2*i) (by omega) (by omega)).trans (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hs
  rw [massBill,le_div_iff₀ (by positivity)]
  linarith only [hs]

theorem every_price (hB : Weighted Q) (hq : Currency Q g) (hp : PriceRow w 1691 p) (hs : PriceRow w 1691 s)
    (tickets : ℕ → ℕ) (h : ∀ i < 381, listOK g w p s t tickets i)
    (i : ℕ) (hi : i < 381) : V (2*i+w) w ≤ massBill (tag t i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have good := h i hi
    rw [listOK,acceptable] at good
    by_cases hl : tickets i = 0
    · simp only [hl,ite_true,decide_eq_true_eq] at good
      rcases good with ⟨_,hb⟩|⟨hip,hb|hb|hb⟩
      · refine (V_le_one _ _).trans ?_
        rw [massBill, le_div_iff₀ (by positivity), one_mul]
        exact_mod_cast hb
      · have hi' : i-1 < i := by omega
        refine (donor (by omega : 2*(i-1) ≤ 2*i) le_rfl).trans ?_
        exact (ih (i-1) hi' (hi'.trans hi)).trans
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity))
      · exact inherit_price hp hip hi hb
      · exact inherit_price hs hip hi hb
    let u := route g (tickets i) ((tickets i >>> 48) % 256)
    let z := tickets i % 2^48
    simp only [hl,ite_false,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨hok,hil,hm,hn,hh,hz,hb⟩ := good
    have p : Path (2*i) (2*i+w) u.l u.h u.e u.r := by
      have ht : Path u.m u.n u.l u.h u.e u.r := route_sound hB hq _ _ hok
      rw [show u.m = 2*i from hm,show u.n=2*i+w from hn] at ht
      exact ht
    refine grant (J:=1600) (K:=min 500 (2*i-1)) (Z:=z) step1600.state hh (by decide)
      rfl clean (by omega) (by omega) (by omega) (lookup t) ?_ p hz hb
    intro d hd _
    let r := (2*i-d)/2
    have hr : r < i := by unfold r; omega
    have hu : 2*r ≤ 2*i-d := by unfold r; omega
    exact (donor hu (le_refl w)).trans (ih r hr (hr.trans hi))


def agrees (z s t : ℕ) : Prop :=
  ∀ i < 1691, cell z (i+1) = min (1024 * offer t (i+1)) (cell s (i+1))
instance (z s t : ℕ) : Decidable (agrees z s t) := by unfold agrees; infer_instance

theorem column (hB : Weighted Q) (hq : Currency Q g) (hp : PriceRow w 1691 p) (hs : PriceRow w 1691 s)
    (tickets : ℕ → ℕ) (h : ∀ i < 381, listOK g w p s t tickets i) (hz : agrees z s t) :
    PriceRow w 1691 z := by
  intro y hy hi
  change V (y+w) w * 2^58 ≤ (cell z y : ℝ)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  rw [hz i (by omega),Nat.cast_min]
  refine le_min ?_ (hs _ hy hi)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have hm : 2*min ((i+1)/2) 380 ≤ i+1 := by omega
  have hq := (donor hm (le_refl w)).trans (every_price hB hq hp hs tickets h _ (by omega))
  refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq ?_
  unfold massBill offer
  ring

#print axioms clean
#print axioms tests
#print axioms route_sound
#print axioms inherit_price
#print axioms every_price
#print axioms column

end CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest.Reweight.Series
end
