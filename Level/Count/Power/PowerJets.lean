module

public import Level.Count.Power.PowerOrbit
public import Level.Count.Power.PowerPoint
public import Level.Count.Power.PowerCut
public import Level.Five.SwapPriceRow
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Roundoff on the first Walsh coefficients

Each site of the next row uses two adjacent sites of the preceding
row. The induction bounds roundoff without any numerical tests on
intermediate magnitudes.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit
open Finset Five.Kraw

def atNat {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | i + 1 => f (i + 1)

theorem atNat_eq {α : Type} (f : ℕ → α) (i : ℕ) : atNat f i = f i := by cases i <;> rfl

def merge (u v x y z : Pair) : Pair := (u.plus v).mid (z.times (x.minus y))

def approx : ℕ → ℕ → ℕ → Pair
  | 0 => fun i _ => if i = 0 then Pair.one else Pair.zero
  | r + 1 => fun i j =>
    let p := fun d t => atNat (fun h => atNat (approx r h) (t % period r)) d
    let q := fun t => if i = 0 then Pair.zero else p (i - 1) t
    merge (p i (j + 1)) (q (j + 1)) (p i j) (q j) (phaseAt (address r j))

noncomputable section

def Fit (r : ℕ) (x : ℂ) (p : Pair) : Prop :=
  ‖x‖ ≤ 2 ^ r ∧ ‖x - p.val‖ ≤ 3 ^ r * 1000000 / (scale : ℝ)

theorem Fit.size {r : ℕ} {x : ℂ} {p : Pair} (h : Fit r x p) :
    ‖p.val‖ ≤ 2 * 3 ^ r := by
  refine (norm_le_norm_sub_add _ x).trans ?_
  rw [norm_sub_rev]
  refine (add_le_add h.2 (h.1.trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) r))).trans ?_
  norm_num [scale]
  linarith only [show 0 ≤ (3 : ℝ) ^ r by positivity]

theorem fit_zero (r : ℕ) : Fit r 0 Pair.zero := by
  simp only [Fit,Pair.zero_val,sub_zero,norm_zero]
  exact ⟨by positivity,by positivity⟩

theorem fit_merge {r : ℕ} {a b c d : ℂ} {u v x y : Pair}
    (hu : Fit r a u) (hv : Fit r b v) (hx : Fit r c x) (hy : Fit r d y)
    {n : ℕ} (hn : n < 65536) :
    Fit (r + 1) ((a + b + chi n * (c - d)) / 2) (merge u v x y (phaseAt n)) := by
  constructor
  · rw [norm_div, Complex.norm_ofNat, pow_succ]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [norm_mul, chi_unit, one_mul]
    linarith only [hu.1, hv.1, hx.1, hy.1, norm_add_le a b, norm_sub_le c d]
  let z := phaseAt n
  have h₀ : ‖a + b - (u.plus v).val‖ ≤ 2 * (3 ^ r * 1000000 / (scale : ℝ)) := by
    rw [Pair.plus_val, add_sub_add_comm, two_mul]
    exact (norm_add_le _ _).trans (add_le_add hu.2 hv.2)
  have h₁ : ‖c - d - (x.minus y).val‖ ≤ 2 * (3 ^ r * 1000000 / (scale : ℝ)) := by
    rw [Pair.minus_val, sub_sub_sub_comm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hx.2 hy.2)
  have h₂ : ‖(x.minus y).val‖ ≤ 4 * 3 ^ r := by
    rw [Pair.minus_val]
    exact (norm_sub_le _ _).trans ((add_le_add hx.size hy.size).trans_eq (by ring))
  have h₃ : ‖chi n * (c - d) - z.val * (x.minus y).val‖ ≤
      2 * (3 ^ r * 1000000 / (scale : ℝ)) + 400000 / (scale : ℝ) * (4 * 3 ^ r) := by
    rw [show chi n * (c - d) - z.val * (x.minus y).val =
        chi n * (c - d - (x.minus y).val) + (chi n - z.val) * (x.minus y).val by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, chi_unit, one_mul]
    exact add_le_add h₁ (mul_le_mul (phaseAt_error hn) h₂ (norm_nonneg _) (by positivity))
  have h₄ := (norm_sub_le_norm_sub_add_norm_sub (chi n * (c - d)) (z.val * (x.minus y).val)
    (z.times (x.minus y)).val).trans (add_le_add h₃ (z.times_error _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add le_rfl ((u.plus v).mid_error (z.times (x.minus y)))).trans ?_)
  rw [← sub_div, norm_div, Complex.norm_ofNat, add_sub_add_comm, pow_succ]
  have h₅ := (norm_add_le _ _).trans (add_le_add h₀ h₄)
  norm_num [scale] at h₅ ⊢
  linarith only [h₅, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := r)]

theorem approx_fit {r : ℕ} (hr : r ≤ 15) (i j : ℕ) :
    Fit r (coef r i (slot r j)) (approx r i j) := by
  induction r generalizing i j with
  | zero =>
    rw [initial, approx]
    by_cases hi : i = 0
    · norm_num [hi,Fit,Pair.one_val,scale]
    simp only [ite_eq_right hi]
    exact fit_zero 0
  | succ r ih =>
    have hr' : r ≤ 15 := by omega
    have hh (d t : ℕ) : Fit r (coef r d (slot r t)) (approx r d (t % period r)) := by
      simpa only [slot_mod hr'] using ih hr' d (t % period r)
    have hp (t : ℕ) : Fit r (prev r i (slot r t))
        (if i = 0 then Pair.zero else approx r (i - 1) (t % period r)) := by
      unfold prev
      split
      · exact fit_zero _
      exact hh _ _
    rw [slot_step (by omega), approx]
    simp only [atNat_eq]
    exact fit_merge (hh i (j + 1)) (hp (j + 1)) (hh i j) (hp j)
      (show address r j < 65536 from Nat.mod_lt _ (by decide))

theorem local_sq (i j : ℕ) :
    ‖coef 15 i (slot 15 j)‖ ^ 2 ≤
      1001 / 1000 * ((approx 15 i (j % period 15)).sq : ℝ) / (scale : ℝ) ^ 2 +
        1001 * (3 ^ 15 * 1000000 / (scale : ℝ)) ^ 2 := by
  let y := approx 15 i (j % period 15)
  let e := (3 : ℝ) ^ 15 * 1000000 / (scale : ℝ)
  have h : ‖coef 15 i (slot 15 j)‖ ≤ e + ‖y.val‖ := by
    refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)
    have h := (approx_fit (by decide : 15 ≤ 15) i (j % period 15)).2
    rw [slot_mod (by decide : 15 ≤ 15)] at h
    exact h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_div_assoc, ← Pair.norm_sq]
  change (e + ‖y.val‖) ^ 2 ≤ 1001 / 1000 * ‖y.val‖ ^ 2 + 1001 * e ^ 2
  linarith only [sq_nonneg (‖y.val‖ - 1000 * e)]

end

def mass (i b : ℕ) : ℕ :=
  acc (fun l => (atNat (approx 15 i) ((32 * b + l) % period 15)).sq) 432

def checkMass (i b : ℕ) : Bool :=
  decide (1001 * mass i b + 1001000 * 432 * (3 ^ 15 * 1000000) ^ 2 ≤ limit i * scale ^ 2)

def OrbitTests : Prop := ∀ i < 3, ∀ b < 512, checkMass i b = true

noncomputable section

theorem mass_bound {i b : ℕ} (h : checkMass i b = true) :
    ∑ l ∈ range 432, ‖coef 15 i (slot 15 (32 * b + l))‖ ^ 2 ≤ (limit i : ℝ) / 1000 := by
  have hm : 1001 * mass i b + 1001000 * 432 * (3 ^ 15 * 1000000) ^ 2 ≤ limit i * scale ^ 2 :=
    of_decide_eq_true h
  have hn : (1001 : ℝ) * mass i b + 1001000 * 432 * (3 ^ 15 * 1000000 : ℝ) ^ 2 ≤
      (limit i : ℝ) * (scale : ℝ) ^ 2 := by exact_mod_cast hm
  simp only [mass,acc_eq,atNat_eq,Nat.cast_sum] at hn
  refine (sum_le_sum (fun l _ => local_sq i (32 * b + l))).trans ?_
  rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  norm_num [scale] at hn ⊢
  linarith only [hn]

theorem OrbitTests.bound (h : OrbitTests) : OrbitBound 15 400 energy := by
  intro x hx i _
  rw [energy]
  split
  next hi =>
    obtain ⟨j, hj, he⟩ := energy_shift hx i
    have hb : j / 32 < 512 := by omega
    let f (l : ℕ) := ‖coef 15 i (slot 15 (32 * (j / 32) + l))‖ ^ 2
    let g (l : ℕ) := j % 32 + l
    have hsub : (range (400 + 1)).image g ⊆ range 432 := by
      intro t ht
      obtain ⟨l, hl, rfl⟩ := mem_image.mp ht
      rw [mem_range] at hl ⊢
      dsimp only [g]
      omega
    refine le_trans ?_ (mass_bound (h _ hi _ hb))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun _ _ _ => sq_nonneg _))
    rw [sum_image (show Set.InjOn g _ from fun _ _ _ _ heq => Nat.add_left_cancel heq)]
    exact sum_le_sum fun l _ => by
      dsimp only [f,g]
      rw [he, show 32 * (j / 32) + (j % 32 + l) = j + l by omega]
  exact sum_U_sq (by decide) (by decide) hx i

end
end CollatzLocal.Narrow.Orbit
end

/-!
# Integer kernel moments for the final block

Replacing one positive factor by a negative factor gives the next
coefficient row by a single first-order difference. Both the Cauchy
weights and their dual bounds are supplied as natural numbers.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit
open Finset Polynomial Five Five.Kraw

def difference (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | l + 1 => f (l + 1) - f l - difference f l

def signed (M : ℕ) : ℕ → ℕ → ℤ
  | 0 => fun l => ((M.factorial / (l.factorial * (M - l).factorial) : ℕ) : ℤ)
  | i + 1 => difference (signed M i)

theorem signed_eq {M i l : ℕ} (hi : i ≤ M) (hl : l ≤ M) :
    (signed M i l : ℝ) = K M i l := by
  induction i generalizing l with
  | zero =>
    simp [signed, ← Nat.choose_eq_factorial_div_factorial hl, K, row, coeff_one_add_X_pow]
  | succ i ih =>
    have he : row M (i + 1) + row M (i + 1) * X = row M i - row M i * X := by
      unfold row
      rw [show M - i = M - (i + 1) + 1 by omega,
        pow_succ (1 + X : ℝ[X]) (M - (i + 1)), pow_succ (1 - X : ℝ[X]) i]
      ring
    have hr (d : ℕ) : K M (i + 1) (d + 1) + K M (i + 1) d =
        K M i (d + 1) - K M i d := by
      simpa only [K,coeff_add,coeff_sub,coeff_mul_X] using congrArg (fun p => p.coeff (d + 1)) he
    rw [signed]
    induction l with
    | zero =>
      rw [difference, ih (by omega) (by omega)]
      symm
      simpa [K] using congrArg (fun p => p.coeff 0) he
    | succ l il =>
      rw [difference, Int.cast_sub, Int.cast_sub, ih (by omega) hl, ih (by omega) (by omega),
        il (by omega), ← hr, add_sub_cancel_right]

def weightDen : ℕ := 1000000000000
def priceDen : ℕ := 2 ^ 90

def eNum (i : ℕ) : ℕ := if i < 3 then limit i else 500 * (15 : ℕ).choose i

def kernelNum (M : ℕ) (w : ℕ → ℕ) (l : ℕ) : ℕ :=
  acc (fun i => w i * (signed M (i + 1) l).natAbs ^ 2) 16

def momentNum (M : ℕ) (w : ℕ → ℕ) (z : ℕ) : ℕ :=
  acc (fun l => kernelNum M w l * (z ^ 2) ^ l * (1000 ^ 2) ^ (M - l)) (M + 1)

def momentDen (M : ℕ) : ℕ := 4 ^ M * weightDen * (1000 ^ 2) ^ M

def weightTest (w c : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (0 < w i ∧ eNum i * acc c 16 * weightDen ≤ 4000 * c i * w i)

def weightsTest (w c : ℕ → ℕ) : Bool :=
  decide (0 < acc c 16) && Swap.checkRange (weightTest w c) 0 16

def momentTest (M : ℕ) (w : ℕ → ℕ) (z v : ℕ) : Bool :=
  decide (4 * momentNum M w z * priceDen ≤ v * momentDen M)

noncomputable section

def weights (w : ℕ → ℕ) (i : ℕ) : ℝ := (w i : ℝ) / weightDen

theorem energy_eq (i : ℕ) : energy i = (eNum i : ℝ) / 1000 := by
  unfold eNum energy
  split
  · rfl
  push_cast
  ring

theorem weights_of_test {w c : ℕ → ℕ} (h : weightsTest w c = true) :
    OrbitWeights 15 energy (weights w) := by
  rw [weightsTest,Bool.and_eq_true] at h
  have hc : (0 : ℝ) < acc c 16 := Nat.cast_pos.mpr (of_decide_eq_true h.1)
  have hb (i : ℕ) (hi : i ≤ 15) :
      0 < w i ∧ eNum i * acc c 16 * weightDen ≤ 4000 * c i * w i :=
    of_decide_eq_true (Swap.checkRange_sound h.2 (Nat.zero_le i) (by omega))
  have hd : (0 : ℝ) < weightDen := by norm_num [weightDen]
  have hw (i : ℕ) (hi : i ≤ 15) : 0 < weights w i :=
    div_pos (Nat.cast_pos.mpr (hb i hi).1) hd
  refine ⟨hw,?_⟩
  calc
    _ ≤ ∑ i ∈ range (15 + 1), 4 * (c i : ℝ) / acc c 16 := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range_succ_iff.mp hi
      rw [energy_eq, div_le_div_iff₀ (hw i hi') hc, weights]
      have hu : (eNum i : ℝ) * acc c 16 * weightDen ≤ 4000 * (c i : ℝ) * w i := by
        exact_mod_cast (hb i hi').2
      field_simp
      linarith only [hu]
    _ = 4 := by
      rw [← sum_div, ← mul_sum, ← Nat.cast_sum, ← acc_eq, mul_div_cancel_right₀ _ hc.ne']

theorem kernel_eq {M : ℕ} (hm : 16 ≤ M) (w : ℕ → ℕ) {l : ℕ} (hl : l ≤ M) :
    orbitKernel 15 M (weights w) l = 4 * (kernelNum M w l : ℝ) / (4 ^ M * weightDen) := by
  rw [orbitKernel, kernelNum, acc_eq, Nat.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hm' : i + 1 ≤ M := by rw [mem_range] at hi; omega
  have he : Tilt.D M (i + 1) l = 2 * ((2 : ℝ) ^ M)⁻¹ * K M (i + 1) l := by
    rw [Tilt.D, K, row, mul_comm ((1 - X : ℝ[X]) ^ (i + 1))]
  have hn : ((signed M (i + 1) l).natAbs : ℝ) ^ 2 = K M (i + 1) l ^ 2 := by
    rw [← signed_eq hm' hl]
    simp
  rw [he, weights, Nat.cast_mul, Nat.cast_pow, hn, mul_pow, mul_pow, inv_pow,
    ← pow_mul, mul_comm M 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  ring

theorem moment_eq {M : ℕ} (hm : 16 ≤ M) (w : ℕ → ℕ) (z : ℕ) :
    orbitMoment M (weights w) (z / 1000 : ℝ) =
      4 * (momentNum M w z : ℝ) / momentDen M := by
  rw [orbitMoment, momentNum, acc_eq, Nat.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range_succ_iff.mp hl
  rw [kernel_eq hm w hl', momentDen]
  push_cast
  rw [div_pow, div_pow, show (1000 : ℝ) ^ 2 = 1000000 by norm_num,
    show (1000000 : ℝ) ^ M = 1000000 ^ l * 1000000 ^ (M - l) by
      rw [← pow_add, Nat.add_sub_of_le hl']]
  have hd : (0 : ℝ) < weightDen := by norm_num [weightDen]
  field_simp

theorem moment_of_test {M : ℕ} (hm : 16 ≤ M) {w : ℕ → ℕ} {z v : ℕ}
    (h : momentTest M w z v = true) :
    orbitMoment M (weights w) (z / 1000 : ℝ) ≤ (v : ℝ) / priceDen := by
  have hm' : 4 * momentNum M w z * priceDen ≤ v * momentDen M := of_decide_eq_true h
  have hd : 0 < momentDen M := by unfold momentDen weightDen; positivity
  rw [moment_eq hm, div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by norm_num [priceDen])]
  exact_mod_cast hm'

end
end CollatzLocal.Narrow.Orbit
end
