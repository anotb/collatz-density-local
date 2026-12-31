module
public import D37DeltaBloomBill
public import D37DeltaBloomCycle

/-! Transfer the two terminal charge matrices one coordinate at a time. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Decode.Cycle
open Finset Packed
open _root_.CollatzLocal.Dyad.Turn
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem pairRows :
    ∀ x ∈ tritSet, ∀ y ∈ tritSet, twoFlow x y ≤ 18*twoCell x y ∧
      18*twoCell x y + twoFlow x ((14*y)%27) = twoSums x + twoFlow x y := by decide +kernel
theorem tripleRows :
    ∀ x ∈ tritSet, ∀ y ∈ tritSet, threeFlow x y ≤ 18*threeCell x y ∧
      18*threeCell x y + threeFlow x ((14*y)%27) = threeSums x + threeFlow x y := by decide +kernel
theorem pairEnd :
    ∀ x ∈ tritSet, twoLast x ≤ 18*twoSums x ∧
      18*twoSums x + twoLast ((14*x)%27) = 3197852659390316924 + twoLast x := by decide +kernel
theorem tripleEnd :
    ∀ x ∈ tritSet, threeLast x ≤ 18*threeSums x ∧
      18*threeSums x + threeLast ((14*x)%27) = 597913584616180806 + threeLast x := by decide +kernel

variable {m : ℕ} {B : Finset ℕ}

theorem positive (m : ℕ) (B : Finset ℕ) (i : ℕ) : 0 ≤ kept m B i := by
  unfold kept
  positivity

theorem cover (hm : 3 ≤ m) (B : Finset ℕ) (u : List ℕ)
    (w f : ℕ → ℕ → ℕ) (r g : ℕ → ℕ) (D : ℕ)
    (hf : ∀ x ∈ tritSet, ∀ y ∈ tritSet, f x y ≤ 18*w x y ∧
      18*w x y + f x ((14*y)%27) = r x+f x y)
    (hg : ∀ x ∈ tritSet, g x ≤ 18*r x ∧ 18*r x + g ((14*x)%27) = D+g x)
    (he : ∀ x ∈ tritSet, ∀ y ∈ tritSet, paired.pairs u x y = w x y) :
    (∑ x ∈ tritSet, kept m B x * ∑ y ∈ tritSet, kept m B y * (paired.pairs u x y : ℚ)) ≤
      ((B.card:ℚ)/18)^2 * D := by
  have h (x : ℕ) (hx : x ∈ tritSet) :
      (∑ y ∈ tritSet, kept m B y * (paired.pairs u x y : ℚ)) ≤
        (B.card:ℚ)/18 * r x := by
    refine le_trans (le_of_eq ?_) (move hm B (w x) (f x) (r x) (hf x hx))
    exact sum_congr rfl fun y hy => by rw [he x hx y hy]
  refine (sum_le_sum (s:=tritSet) (fun x hx =>
    mul_le_mul_of_nonneg_left (h x hx) (positive m B x))).trans ?_
  rw [sq,mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (move hm B r g D hg) (by positivity))
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def price (P : Prices) (m : ℕ) (B : Finset ℕ) (u : List ℕ) (p : ℚ) :=
  ∑ z ∈ lagSet, ∑ x ∈ tritSet, ∑ y ∈ tritSet, kept m B x * (kept m B y *
    (p/(3:ℚ)^m * ∑ e ∈ range (period u).toNat, P.turn u ⟨z,e,x,y⟩))

theorem priced {p : ℚ} {u : List ℕ} {D : ℕ} {q : ℚ} (hp : 0 ≤ p)
    (hc : (∑ x ∈ tritSet, kept m B x * ∑ y ∈ tritSet, kept m B y * (paired.pairs u x y : ℚ)) ≤
      ((B.card:ℚ)/18)^2 * D)
    (hd : (2:ℚ)^u.length * 8 / meanPi * D ≤ q) :
    price paired m B u p ≤ ((B.card:ℚ)/18)^2 * (p/(3:ℚ)^m) * q := by
  let c := p/(3:ℚ)^m * ((2:ℚ)^u.length * 8 / meanPi)
  have hn : 0 ≤ c := by unfold c meanPi; positivity
  calc
    _ ≤ c * (∑ x ∈ tritSet, kept m B x * ∑ y ∈ tritSet, kept m B y * (paired.pairs u x y : ℚ)) := by
      rw [price,sum_comm,mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm,mul_left_comm c, mul_sum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum,← mul_sum,← mul_sum]
      have h := mul_le_mul_of_nonneg_left (paired.fold_at u x y) (by positivity : 0 ≤ p/(3:ℚ)^m)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (positive m B y))
        (positive m B x)).trans_eq ?_
      unfold c
      ring
    _ ≤ c * (((B.card:ℚ)/18)^2 * D) := mul_le_mul_of_nonneg_left hc hn
    _ = ((B.card:ℚ)/18)^2 * (p/(3:ℚ)^m) * ((2:ℚ)^u.length * 8 / meanPi * D) := by unfold c; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem pair (hm : 3 ≤ m) (B : Finset ℕ) {p : ℚ} (hp : 0 ≤ p) :
    price paired m B [0,0] p ≤ ((B.card:ℚ)/18)^2 * (p/(3:ℚ)^m) * (11*18^2*4096*mean00) :=
  priced hp (cover hm B [0,0] twoCell twoFlow twoSums twoLast _ pairRows pairEnd
    (fun _ hx _ hy => (matrix_pair hx hy).1)) (by norm_num [meanPi,mean00])

theorem triple (hm : 3 ≤ m) (B : Finset ℕ) {p : ℚ} (hp : 0 ≤ p) :
    price paired m B [0,1,0] p ≤ ((B.card:ℚ)/18)^2 * (p/(3:ℚ)^m) * (11*18^2*8192*mean010) :=
  priced hp (cover hm B [0,1,0] threeCell threeFlow threeSums threeLast _ tripleRows tripleEnd
    (fun _ hx _ hy => (matrix_pair hx hy).2)) (by norm_num [meanPi,mean010])

#print axioms pair
#print axioms triple
end CollatzLocal.Narrow.DensityRoute.Port.Decode.Cycle
end
