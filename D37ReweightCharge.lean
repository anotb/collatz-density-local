module
public import D37ReweightRamp
public import D37RebillPath
public import D37RebillChecks

/-! Apply the same two-step energy estimate with a weighted branch. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest.Reweight
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 35000


open Relax.Paid (diagonalNum upperRoot rootStep fastDigit)
open Prefix
variable {D n m k H d z : ℕ} {J : Finset ℕ} {A : Finset BWord} {Q : ℝ} {x : Pack.Row}

private theorem improve_upper (n : ℕ) {x : ℕ} (hx : 0 < x) : n ≤ rootStep n x ^ 2 := by
  have h₀ := Nat.lt_mul_div_succ n hx
  have h₁ : x + (n / x + 1) ≤ 2 * rootStep n x := by unfold rootStep; omega
  have h₂ : (n : ℤ) < (x : ℤ) * ((n / x : ℕ) + 1 : ℤ) := by exact_mod_cast h₀
  have h₃ : (x : ℤ) * ((x : ℤ) + ((n / x : ℕ) + 1 : ℤ)) ≤
      (x : ℤ) * (2 * (rootStep n x : ℤ)) := by exact_mod_cast Nat.mul_le_mul_left x h₁
  have h : (n : ℤ) ≤ (rootStep n x : ℤ) ^ 2 := by
    linarith only [h₂,h₃,sq_nonneg ((rootStep n x : ℤ) - x)]
  exact_mod_cast h

private theorem upperRoot_bound (n : ℕ) : n ≤ upperRoot n ^ 2 := by
  unfold upperRoot
  exact improve_upper n (Nat.succ_pos _)


private theorem diagonal_bound (H n : ℕ) :
    2 ^ 28 * ((3 : ℝ) ^ n / 2 ^ H) ≤ (diagonalNum H n : ℝ) := by
  have h : 2 ^ 28 * 3 ^ n ≤ 2 ^ H * diagonalNum H n :=
    (Nat.lt_mul_div_succ _ (by positivity : 0 < 2 ^ H)).le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (diagonalNum H n : ℝ)]
  exact_mod_cast h


private theorem fastDigit_eq (x i : ℕ) : fastDigit x i = Batch.digit x i := by
  rw [fastDigit, Batch.digit, Nat.shiftRight_eq_div_pow, Batch.base_two, ← pow_mul]




def adjusted (m k n H d p y : ℕ) :=
  let a := feeSq (pick m n) (m+1-d)
  let b := feeSq (pick m n) (k+1-d)
  let M := 2^28*y + diagonalNum H k * p
  let N := 2^28*y + diagonalNum H n * p
  upperRoot (((a-b)*M+b*N)/2^80+1)

def innerTerm (m n H : ℕ) (x : Pack.Row) (d : ℕ) : ℕ :=
  adjusted m (splitAt m n) n H d (fastDigit x.p d) (fastDigit x.y d)

private theorem charge_round (H n : ℕ) (x : Pack.Row) :
    charge H n x ≤ ((2:ℝ)^28 * x.y + diagonalNum H n * (x.p:ℝ)) / 2^72 := by
  have h := mul_le_mul_of_nonneg_right (diagonal_bound H n)
    (Nat.cast_nonneg (α := ℝ) x.p)
  unfold charge Pack.scale
  push_cast
  linarith only [h]

theorem charge_upper (hm : m ≤ k) (n H d : ℕ) (x : Pack.Row) :
    (price (pick m n) (m+1-d)^2 - price (pick m n) (k+1-d)^2) * charge H k x +
      price (pick m n) (k+1-d)^2 * charge H n x ≤
      ((adjusted m k n H d x.p x.y : ℝ) / 2^60)^2 := by
  let a := feeSq (pick m n) (m+1-d)
  let b := feeSq (pick m n) (k+1-d)
  let M := 2^28*x.y + diagonalNum H k*x.p
  let N := 2^28*x.y + diagonalNum H n*x.p
  have hba : b ≤ a := decreasing _ (by omega)
  have hu : (a-b)*M+b*N ≤ 2^80 * adjusted m k n H d x.p x.y ^ 2 :=
    (Nat.lt_mul_div_succ _ (by decide : 0 < 2^80)).le.trans
      (Nat.mul_le_mul_left _ (upperRoot_bound _))
  have hr : ((a:ℝ)-b)*(2^28*(x.y:ℝ) + diagonalNum H k*(x.p:ℝ))+
      b*(2^28*(x.y:ℝ) + diagonalNum H n*(x.p:ℝ)) ≤
      2^80 * (adjusted m k n H d x.p x.y : ℝ)^2 := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hu
    unfold M N at hcast
    push_cast [Nat.cast_sub hba] at hcast
    norm_num
    exact hcast
  have hba' : (b:ℝ) ≤ a := Nat.cast_le.mpr hba
  rw [price,price,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hc : 0 ≤ (a : ℝ)/2^128 - b/2^128 :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right hba' (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_left (charge_round H k x) hc)
    (mul_le_mul_of_nonneg_left (charge_round H n x)
      (by positivity : 0 ≤ (b:ℝ)/2^128))).trans ?_
  linarith only [hr]


theorem split_bound (hz : Sound z) (hs : reciprocalOK z) (h7 : 7 ≤ m)
    (hm : m ≤ n) (hn : n ≤ D) (hA : A ⊆ live H)
    (ha : ∀ w ∈ A, ones w ∈ J) (hd : ∀ d ∈ J, 7 ≤ d ∧ d ≤ m ∧ d ≤ H)
    (hp : Control J Q m n) (hq : 0 ≤ Q) (hc : Cert (factor z) 24 H x) (ht : H ≤ 10000) :
    energy (detail m n (W z ((h7.trans hm).trans hn) (refHead D A))) ≤
      Q * ∑ d ∈ J, ((innerTerm m n H x d : ℝ)/2^60)^2 := by
  let k := splitAt m n
  have hmk : m ≤ k := le_max_left _ _
  have hkn : k ≤ n := max_le hm (Nat.sub_le _ _)
  have hd' (d : ℕ) (h : d ∈ J) := And.intro (hd d h).1 (hd d h).2.1
  rw [divide hmk hkn]
  have h1 := portion h7 le_rfl hmk hkn hn (stop_subset hA) ha hd' hp hq z
  have h2 := portion h7 hmk hkn le_rfl hn (stop_subset hA) ha hd' hp hq z
  refine le_trans (add_le_add h1 h2) ?_
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun d hj => ?_) hq
  have hv := hc.bound ht (hd d hj).2.2
  have u := paid_detail hz hs h7 hmk (hkn.trans hn) hA (hd d hj).1 hv
  have v := paid_detail hz hs h7 hm hn hA (hd d hj).1 hv
  rw [divide hmk hkn] at v
  have hle : price (pick m n) (k+1-d)^2 ≤ price (pick m n) (m+1-d)^2 :=
    pow_le_pow_left₀ ((positive _ _).le) (antitone_price _ (by omega)) 2
  have hs₁ := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hle)
  have hs₂ := mul_le_mul_of_nonneg_left v (sq_nonneg (price (pick m n) (k+1-d)))
  rw [innerTerm,fastDigit_eq,fastDigit_eq]
  refine le_trans ?_ (charge_upper hmk n H d (Pack.readHead x d))
  linarith only [hs₁,hs₂]



#print axioms charge_upper
#print axioms split_bound

end CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest.Reweight
end
