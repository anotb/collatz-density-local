module
public import ExactQuote
public import BandGap

/-!
# Counting starts at the landing threshold

A branch that cannot continue through its larger sibling terminates
with two different starts. The two starts may share a stem, so this
proof compares the cardinalities of the actual families directly.
The terminal budget is 2^b where b = 4m−n at the two exponents here.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Close
open Rise FourRoute.Ten.Tree Finset Five
open Renew (Estimate)
open Improve
set_option maxHeartbeats 1200000

variable {m n b a c f y z N X K V d e r U : ℕ} {p : Prices m n} {w : ℕ → ℕ → ℕ}

structure Fare (m n b : ℕ) : Prop where
  rate : 9*n ≤ 10*m
  near : 7^m ≤ 2^b
  pair : 16^m ≤ 2^b*2^n

structure Offer (p : Prices m n) (w : ℕ → ℕ → ℕ) (f : ℕ) : Prop where
  tip : f ≤ w 1 5
  bound : ∀ c y, c ≤ 13 → w c y ≤ 134217727
  allowed : ∀ c y, c ≤ 13 → 268435456*w c y ≤ bill p w c y

def Proof (p : Prices m n) (f : ℕ) : Prop := ∃ w, Offer p w f

theorem exact_offer {v : ℕ → ℕ → ℕ} {t : ℕ}
    (upper : ∀ c z, c ≤ 13 → w c z ≤ 134217727)
    (rows : ∀ c z, c ≤ 13 → row p w c z) (lower : Below v w)
    (value : f ≤ pricesAfter p v t 1 5) : Proof p f := by
  have base := to_advance upper rows
  have valid : Below w (raisePrice p w) := by
    intro c y hc
    exact (base c y hc).trans (min_le_min_left _ (Nat.div_le_div_right (bill_ge p w c y)))
  have good := raise_closed valid t
  have tip := value.trans (compare_prices (p:=p) lower t 1 5 (by decide))
  refine ⟨pricesAfter p w t, tip, fun c y hc => (good c y hc).trans (min_le_left ..),?_⟩
  intro c y hc
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (by decide)).mp ((good c y hc).trans (min_le_right ..))

private theorem more (h : Estimate m n X K z V d) (he : d ≤ e) :
    Estimate m n X K z V e :=
  le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he n))

private theorem finish (hx : X ≤ r*z) (hv : V ≤ U) (hp : r^m ≤ 2^b*d^n) :
    Estimate m n X (2^b*U^n) z V d := by
  unfold Renew.Estimate
  calc
    _ ≤ (r*z)^m * U^n := Nat.mul_le_mul (Nat.pow_le_pow_left hx m) (Nat.pow_le_pow_left hv n)
    _ = r^m * (z^m*U^n) := by rw [mul_pow,mul_assoc]
    _ ≤ 2^b*d^n * (z^m*U^n) := Nat.mul_le_mul_right _ hp
    _ = _ := by ring

private theorem one_start (q : Fare m n b) (hx : X ≤ 7*z) (hv : V ≤ U) (hd : 0 < d) :
    Estimate m n X (2^b*U^n) z V d :=
  finish hx hv (q.near.trans (Nat.le_mul_of_pos_right _ (pow_pos hd n)))

private theorem pair_start (q : Fare m n b) (hx : X ≤ 16*z) (hv : V ≤ U) (hd : 2 ≤ d) :
    Estimate m n X (2^b*U^n) z V d :=
  finish hx hv (q.pair.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd n)))

private theorem tree (q : Fare m n b) (t : Offer p w f) (N k : ℕ) :
    ∀ c y, N*2^13 ≤ rank c y+k → Active c y → 0 < (family N y).card →
      Estimate m n (3*N) (2^b*134217727^n) (3*y+1) (w c y) (family N y).card := by
  induction k with
  | zero =>
    intro c y hk h hn
    have hr : rank c y ≤ y * 2^13 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    exact one_start q (by omega) (t.bound c y h.1) hn
  | succ k ih =>
    intro c y hk h hn
    by_cases hs : 3*N ≤ 7*(3*y+1)
    · exact one_start q hs (t.bound c y h.1) hn
    rcases alternative h (by omega : 4*y+1 < N) with up | stop
    · have top := ih _ _ (by have := h.rank_rise; omega) h.rise up
      have gain := top.reprice (x:=3*y+1) (a:=4) (b:=1) (p:=p.a) (D:=268435456)
        (by decide) (by omega) (by rw [one_pow,mul_one]; exact p.rise)
      have price := t.allowed c y h.1
      unfold bill at price
      rcases Nat.eq_zero_or_pos c with hc | hc
      · rw [ite_eq_left hc,add_zero] at price
        exact more (gain.collect (by decide) price) (rise_count N y)
      rw [ite_eq_right hc.ne'] at price
      rcases show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega with hy | hy | hy
      · rw [hy] at price
        simp only [show (0:ℕ) ≠ 1 by decide,show (0:ℕ) ≠ 2 by decide,ite_false,add_zero] at price
        exact more (gain.collect (by decide) price) (rise_count N y)
      · have he := relation_one hy
        rw [ite_eq_left hy,show (4*y-1)/3 = child y 2 by omega] at price
        have branch := h.one hc hy
        have side := ih _ _ (by have := h.rank_one hc hy; omega) branch (available branch (by omega))
        have next := side.reprice (x:=3*y+1) (a:=4*y) (b:=3*y+1) (p:=quote p.b y)
          (D:=268435456) (by omega) (by rw [he,mul_comm]; exact le_rfl) (quote_price q.rate p.one y)
        exact more ((gain.join next).collect (by decide) price) (split_one N h hy)
      · have he := relation_two hy
        rw [ite_eq_right (by omega : y%3 ≠ 1),ite_eq_left hy,
          show (2*y-1)/3 = child y 1 by omega] at price
        have branch := h.two hc hy
        have side := ih _ _ (by have := h.rank_two hc hy; omega) branch (available branch (by omega))
        have next := side.reprice (x:=3*y+1) (a:=2*y) (b:=3*y+1) (p:=quote p.d y)
          (D:=268435456) (by omega) (by rw [he,mul_comm]; exact le_rfl) (quote_price q.rate p.two y)
        exact more ((gain.join next).collect (by decide) price) (split_two N h hy)
    · exact pair_start q stop.2 (t.bound c y h.1) stop.1

def charge (m n b : ℕ) := 2^b*134217727^n*16^m
def baseCost (m n f : ℕ) := 3^m*f^n

theorem exact_power (q : Fare m n b) (t : Proof p f) (N : ℕ) (h : 6 ≤ N) :
    baseCost m n f * N^m ≤ charge m n b * (clockBand N).card^n := by
  obtain ⟨w,t⟩ := t
  have hg := tree q t N (N*2^13) 1 5 (Nat.le_add_left ..) start (root_ready h)
  calc
    _ = (3*N)^m * f^n := by unfold baseCost; rw [mul_pow]; ring
    _ ≤ (3*N)^m * w 1 5 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t.tip n)
    _ ≤ 2^b * 134217727^n * 16^m * (family N 5).card^n := hg
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (family_subset N 5)) n)

#print axioms exact_offer
#print axioms exact_power
end CollatzLocal.Narrow.RangePlus.Close
end
