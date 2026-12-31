module
public import FinalSide
public import FinalFour
import all BandCount

/-! Terminal charge corresponding to a factor four in height. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Close
open Rise FourRoute.Ten.Tree Finset Five
open Renew (Estimate)
open Improve
set_option maxHeartbeats 2000000

variable {m n b c f y z N X V d r U : ℕ} {p : Prices m n} {w : ℕ → ℕ → ℕ}

structure Cheap (p : Prices m n) (b : ℕ) : Prop where
  rate : 9*n ≤ 10*m
  discount : Discount p
  near : 4^m ≤ 2^b
  faint : 16^m*3^n ≤ 3^m*4^n*2^b*1^n
  double : 16^m*1^n ≤ 1^m*2^n*2^b*2^n
  triple : 13^m*1^n ≤ 1^m*1^n*2^b*3^n
  four : 16^m*1^n ≤ 1^m*1^n*2^b*4^n

private theorem settle {a e v d₀ : ℕ} (ha : 0 < a) (he : 0 < e)
    (hx : a*X ≤ r*z) (hv : e*V ≤ v*U) (hd : d₀ ≤ d)
    (hp : r^m*v^n ≤ a^m*e^n*2^b*d₀^n) :
    Estimate m n X (2^b*U^n) z V d := by
  unfold Renew.Estimate
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < a^m * e^n)
  calc
    _ = (a*X)^m * (e*V)^n := by rw [mul_pow,mul_pow]; ring
    _ ≤ (r*z)^m * (v*U)^n := Nat.mul_le_mul (Nat.pow_le_pow_left hx m) (Nat.pow_le_pow_left hv n)
    _ = (r^m*v^n) * (z^m*U^n) := by rw [mul_pow,mul_pow]; ring
    _ ≤ a^m*e^n*2^b*d₀^n * (z^m*U^n) := Nat.mul_le_mul_right _ hp
    _ ≤ a^m*e^n*2^b*d^n * (z^m*U^n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))
    _ = _ := by ring

private theorem end_one (q : Cheap p b) (hx : X ≤ 4*z) (hv : V ≤ U) (hd : 0 < d) :
    Estimate m n X (2^b*U^n) z V d :=
  finish hx hv (q.near.trans (Nat.le_mul_of_pos_right _ (pow_pos hd n)))

private theorem narrow_tree (q : Cheap p b) (t : Offer p w f) (N k : ℕ) :
    ∀ c y, N*2^13 ≤ rank c y+k → Active c y → 0 < (family N y).card →
      Estimate m n (3*N) (2^b*134217727^n) (3*y+1) (w c y) (family N y).card := by
  induction k with
  | zero =>
    intro c y hk h hn
    have hr : rank c y ≤ y * 2^13 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    exact end_one q (by omega) (t.bound c y h.1) hn
  | succ k ih =>
    intro c y hk h hn
    by_cases hs : 3*N ≤ 4*(3*y+1)
    · exact end_one q hs (t.bound c y h.1) hn
    rcases open_or_gap h (by omega : 4*y+1 < N) with up | stop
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
        rcases side_alternative q.discount t h hc hy (by omega : 4*y+1 < N) with landing | low
        · have side := ih _ _ (by have := h.rank_one hc hy; omega) branch landing
          have next := side.reprice (x:=3*y+1) (a:=4*y) (b:=3*y+1) (p:=quote p.b y)
            (D:=268435456) (by omega) (by rw [he,mul_comm]; exact le_rfl) (quote_price q.rate p.one y)
          exact more ((gain.join next).collect (by decide) price) (split_one N h hy)
        exact settle (by decide) (by decide) low.1 low.2 hn q.faint
      · have he := relation_two hy
        rw [ite_eq_right (by omega : y%3 ≠ 1),ite_eq_left hy,
          show (2*y-1)/3 = child y 1 by omega] at price
        have branch := h.two hc hy
        have side := ih _ _ (by have := h.rank_two hc hy; omega) branch (available branch (by omega))
        have next := side.reprice (x:=3*y+1) (a:=2*y) (b:=3*y+1) (p:=quote p.d y)
          (D:=268435456) (by omega) (by rw [he,mul_comm]; exact le_rfl) (quote_price q.rate p.two y)
        exact more ((gain.join next).collect (by decide) price) (split_two N h hy)
    · obtain ⟨hy,hl,hu⟩ := stop
      rcases Nat.eq_zero_or_pos c with hc | hc
      · have := empty_price q.discount t h (Or.inl hc)
        exact settle (by decide) (by decide) (by omega) (by omega)
          (two_starts h hy hl hu) q.double
      rcases crowded h hc hy hl hu with small|many
      · exact settle (by decide) (by decide) (by simpa only [one_mul] using small.1)
          (by simpa only [one_mul] using t.bound c y h.1) small.2 q.triple
      exact settle (by decide) (by decide) (by omega)
        (by simpa only [one_mul] using t.bound c y h.1) many q.four

theorem sharp_power (q : Cheap p b) (t : Proof p f) (N : ℕ) (h : 6 ≤ N) :
    baseCost m n f * N^m ≤ charge m n b * (clockBand N).card^n := by
  obtain ⟨w,t⟩ := t
  have hg := narrow_tree q t N (N*2^13) 1 5 (Nat.le_add_left ..) start (root_ready h)
  calc
    _ = (3*N)^m * f^n := by unfold baseCost; rw [mul_pow]; ring
    _ ≤ (3*N)^m * w 1 5 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t.tip n)
    _ ≤ 2^b * 134217727^n * 16^m * (family N 5).card^n := hg
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (family_subset N 5)) n)

#print axioms sharp_power
end CollatzLocal.Narrow.RangePlus.Close
end
