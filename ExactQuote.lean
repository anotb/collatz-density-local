module
public import ExactStep
public import PriceLift

/-!
# Integer prices for the true height of a side child

At y the usual coefficient ignores (3y+1)/(3y). For all exponents
at least nine tenths one may retain an extra factor
1 + 9 / (10(3y+1)). The only power comparison needed for this
factor is the first-order binomial bound.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Close
open Improve

set_option maxHeartbeats 1200000

variable {m n t y a D : ℕ} {p : Prices m n} {v w : ℕ → ℕ → ℕ}

private theorem first_order (x k : ℕ) : x^k*(x+(k+1)) ≤ (x+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = x^k*(x*(x+(k+1+1))) := by rw [pow_succ,mul_assoc]
      _ ≤ x^k*((x+(k+1))*(x+1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = x^k*(x+(k+1))*(x+1) := by rw [mul_assoc]
      _ ≤ (x+1)^(k+1)*(x+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [← pow_succ]

private theorem nine_price (z : ℕ) :
    (10*(z+1)+9)^10*z^9 ≤ (10*(z+1))^10*(z+1)^9 := by
  let u := 10*(z+1)
  have f := first_order (u-1) 9
  rw [show u-1+1 = u by unfold u; omega,show u-1+(9+1)=u+9 by unfold u; omega] at f
  change (u+9)^10*z^9 ≤ u^10*(z+1)^9
  calc
    _ = ((u+9)*z)^9 * (u+9) := by rw [mul_pow,show (10:ℕ)=9+1 by decide,pow_succ (u+9)]; ring
    _ ≤ ((u-1)*(z+1))^9 * (u+9) := by
      have he : (u+9)*z ≤ (u-1)*(z+1) := by
        rw [show u-1=10*z+9 by unfold u; omega]
        unfold u
        nlinarith
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 9)
    _ = (u-1)^9*(u+9)*(z+1)^9 := by rw [mul_pow,mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ f

private theorem price_ratio (hm : 9*n ≤ 10*m) (z : ℕ) :
    (10*(z+1)+9)^n*z^m ≤ (10*(z+1))^n*(z+1)^m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  apply (Nat.pow_le_pow_iff_left (by decide : (10:ℕ) ≠ 0)).mp
  calc
    _ = ((10*(z+1)+9)^10*z^9)^n * z^k := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_assoc, ← pow_add, ← hk, Nat.mul_comm n 10, Nat.mul_comm m 10]
    _ ≤ ((10*(z+1))^10*(z+1)^9)^n * (z+1)^k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (nine_price z) n) (Nat.pow_le_pow_left (Nat.le_succ z) k)
    _ = _ := by
      rw [mul_pow ((10*(z+1))^10) ((z+1)^9) n,mul_pow ((10*(z+1))^n) ((z+1)^m) 10,
        ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_assoc,← pow_add,← hk,Nat.mul_comm n 10,Nat.mul_comm m 10]

theorem quote_price (hm : 9*n ≤ 10*m) (hp : t^n*a^m ≤ D^n*3^m) (y : ℕ) :
    quote t y ^ n * (a*y)^m ≤ D^n*(3*y+1)^m := by
  let u := 10*(3*y+1)
  have he : quote t y * u ≤ t*(u+9) := by
    unfold quote
    rw [add_mul,mul_add t u 9]
    exact Nat.add_le_add_left ((Nat.div_mul_le_self (9*t) u).trans_eq (mul_comm 9 t)) _
  have hpos : 0 < u := by unfold u; positivity
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < u^n)
  calc
    _ = (quote t y * u)^n * (a*y)^m := by rw [mul_pow (quote t y)]; ring
    _ ≤ (t*(u+9))^n * (a*y)^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he n)
    _ = t^n*a^m * ((u+9)^n*y^m) := by rw [mul_pow,mul_pow]; ring
    _ ≤ D^n*3^m * ((u+9)^n*y^m) := Nat.mul_le_mul_right _ hp
    _ = D^n * ((u+9)^n*(3*y)^m) := by rw [mul_pow]; ring
    _ ≤ D^n * (u^n*(3*y+1)^m) := Nat.mul_le_mul_left _ (price_ratio hm (3*y))
    _ = _ := by ring

theorem bill_ge (p : Prices m n) (w : ℕ → ℕ → ℕ) (c y : ℕ) :
    due p w c y ≤ bill p w c y := by
  unfold due bill
  apply Nat.add_le_add_left
  split
  · exact le_rfl
  split
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  split
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  exact le_rfl

theorem raise_mono (h : Below v w) : Below (raisePrice p v) (raisePrice p w) := by
  intro c z hc
  unfold raisePrice bill
  apply min_le_min_left
  apply Nat.div_le_div_right
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (h _ _ (min_le_left ..))) ?_
  split
  · exact le_rfl
  split
  · exact Nat.mul_le_mul_left _ (h _ _ hc)
  split
  · exact Nat.mul_le_mul_left _ (h _ _ (by omega))
  exact le_rfl

theorem compare_prices (h : Below v w) (t : ℕ) :
    Below (pricesAfter p v t) (pricesAfter p w t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact raise_mono ih

theorem raise_closed (h : Below w (raisePrice p w)) (t : ℕ) :
    Below (pricesAfter p w t) (raisePrice p (pricesAfter p w t)) := by
  induction t with
  | zero => exact h
  | succ t ih => exact raise_mono ih

structure Pay (p : Prices m n) (w : ℕ → ℕ → ℕ) (f : ℕ) : Prop where
  tip : 0 < w 1 5
  bound : ∀ c y, c ≤ 13 → w c y ≤ f*w 1 5
  allowed : ∀ c y, c ≤ 13 → 268435456*w c y ≤ bill p w c y

def Contract (p : Prices m n) (f : ℕ) : Prop := ∃ w, Pay p w f

theorem offer {f : ℕ} (upper : ∀ c z, c ≤ 13 → w c z ≤ 134217727)
    (rows : ∀ c z, c ≤ 13 → row p w c z) (lower : Below v w)
    (charge : 134217727 ≤ f * pricesAfter p v t 1 5) : Contract p f := by
  have base := to_advance upper rows
  have valid : Below w (raisePrice p w) := by
    intro c y hc
    exact (base c y hc).trans (min_le_min_left _ (Nat.div_le_div_right (bill_ge p w c y)))
  have good := raise_closed valid t
  have tip := charge.trans (Nat.mul_le_mul_left f (compare_prices (p:=p) lower t 1 5 (by decide)))
  have pos : 0 < pricesAfter p w t 1 5 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at tip
    omega
  refine ⟨pricesAfter p w t, pos, fun c y hc => ((good c y hc).trans (min_le_left ..)).trans tip,?_⟩
  intro c y hc
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (by decide)).mp ((good c y hc).trans (min_le_right ..))

#print axioms quote_price
#print axioms compare_prices
#print axioms raise_closed
#print axioms offer
end CollatzLocal.Narrow.RangePlus.Close
end
