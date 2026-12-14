module

public import Level.Count.Delay.DelayedDPCode
public import Level.Count.Arc.ArcVector
public import Level.Count.Delay.DelayedTariff
public import Level.Count.Delay.DelayedWindow
public import Level.Count.Delay.DelayedChord
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Coeff
public import Level.Count.Delay.DelayedFare
public import Level.Count.Delay.DelayedShortDefs
public import Level.Count.Arc.ArcMovement

/-!
# Parallel propagation of scalar bounds

A spare high bit in each digit separates adjacent additions. Averaging
rounds upwards. At a purchase time the smaller of the propagated and
quoted bounds is used independently at each digit.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Long
open Finset Diagonal

def adjacent (f : ℕ → ℕ) (i : ℕ) : ℕ := if i + 1 < 1024 then f (i + 1) else 0

def average (f : ℕ → ℕ) (i : ℕ) : ℕ := (f i + adjacent f i + 1) / 2

def graph (q : ℕ) : ℕ → ℕ → ℕ
  | 0 => initial
  | m + 1 => if event (m + 1) then
      fun i => min (average (graph q m) i) (quote q (m + 1) i)
    else average (graph q m)

private theorem pack_eq (d t : ℕ) (f : ℕ → ℕ) :
    pack f d t = vec radix (2 ^ d) (fun i => f (t + i)) := by
  induction d generalizing t with
  | zero => simp [pack, vec]
  | succ d ih =>
    rw [pack, ih, ih, Nat.shiftLeft_eq, pow_succ, mul_two, add_prefix,
      mul_comm _ ((2 : ℕ) ^ _), pow_mul]
    simp only [radix,Nat.add_assoc]

theorem fields (f : ℕ → ℕ) : pack f 10 0 = vec radix 1024 f := by
  simpa only [zero_add, show (2:ℕ)^10 = 1024 by decide] using pack_eq 10 0 f

variable {f g : ℕ → ℕ} {m q i x : ℕ}

private theorem expand (hf : Radix half 1024 f) : Radix radix 1024 f :=
  fun t ht => (hf t ht).trans (by decide)

theorem read_eq (hf : Radix half 1024 f) (hi : i < 1024) :
    read (vec radix 1024 f) i = f i := by
  rw [read, Nat.shiftRight_eq_div_pow, pow_mul]
  exact (expand hf).get hi

theorem adjacent_small (hf : Radix half 1024 f) : Radix half 1024 (adjacent f) := by
  intro j _
  rw [adjacent]
  split
  · exact hf _ (by assumption)
  decide

theorem average_small (hf : Radix half 1024 f) : Radix half 1024 (average f) := by
  intro j hj
  have h := hf _ hj
  have h' := adjacent_small hf _ hj
  change (f j + adjacent f j + 1) / 2 < half
  omega

private theorem shift_eq (hf : Radix half 1024 f) :
    vec radix 1024 f >>> 96 = vec radix 1024 (adjacent f) := by
  rw [Nat.shiftRight_eq_div_pow, vec_head radix 1023 f, vec_tail radix 1023 (adjacent f)]
  change (f 0 + radix * vec radix 1023 (fun i => f (i + 1))) / radix = _
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < radix),
    Nat.div_eq_of_lt (expand hf 0 (by decide)), zero_add,
    show adjacent f 1023 = 0 by simp [adjacent], mul_zero, add_zero]
  exact vec_congr fun i hi => by rw [adjacent, ite_eq_left (by omega : i + 1 < 1024)]

theorem mean_eq (hf : Radix half 1024 f) :
    mean (vec radix 1024 f) = vec radix 1024 (average f) := by
  have ho : Diagonal.copies radix 1024 = vec radix 1024 (fun _ => 1) := by
    simpa only [one_mul] using copies_eq (by decide : 1 < radix) 1024 1
  have hs : Radix radix 1024 (fun i => f i + adjacent f i + 1) := by
    intro i hi
    have h := hf _ hi
    have h' := adjacent_small hf _ hi
    change f i + adjacent f i + 1 < radix
    rw [show radix = half * 2 by decide]
    omega
  have he (z : ℕ) : mean z = Diagonal.drop 96 1024 1
      (z + (z >>> 96) + Diagonal.copies radix 1024) := by
    unfold mean Diagonal.drop copies Diagonal.copies half radix
    rw [show 96 - 1 = 95 by decide]
  rw [he, shift_eq hf, ho, add_vec, add_vec]
  exact drop_eq (by decide : 0 < 96) (by decide : 1 ≤ 96) hs

theorem smaller_eq (hf : Radix half 1024 f) (hg : Radix half 1024 g) :
    smaller (vec radix 1024 f) (vec radix 1024 g) =
      vec radix 1024 (fun i => min (f i) (g i)) := by
  have hm : maximum 96 1024 (vec radix 1024 f) (vec radix 1024 g) =
      vec radix 1024 (fun i => max (f i) (g i)) :=
    maximum_eq (w := 95) hf hg
  have he (x y : ℕ) : smaller x y = x + y-maximum 96 1024 x y := by
    unfold smaller maximum copies Diagonal.copies half radix
    rw [show 96 - 1 = 95 by decide]
  rw [he,add_vec, hm, sub_vec (fun i _ => by change max (f i) (g i) ≤ f i + g i; omega)]
  exact vec_congr fun _ _ => by omega

theorem quote_small (q m : ℕ) : Radix half 1024 (quote q m) := by
  intro i _
  rw [quote]
  split
  · exact (min_le_left _ _).trans_lt (by decide)
  decide

private theorem initial_ok : ∀ i < 1024, initial i < half := by decide +kernel

theorem graph_small (q m : ℕ) : Radix half 1024 (graph q m) := by
  induction m with
  | zero => exact initial_ok
  | succ m ih =>
    rw [graph]
    split
    · exact fun i hi => (min_le_left _ _).trans_lt (average_small ih i hi)
    exact average_small ih

theorem step_eq (q m : ℕ) :
    step q (m + 1) (vec radix 1024 (graph q m)) = vec radix 1024 (graph q (m + 1)) := by
  rw [step, graph, mean_eq (graph_small _ _)]
  split
  · rw [fields]
    exact smaller_eq (average_small (graph_small _ _)) (quote_small _ _)
  rfl

end CollatzLocal.Narrow.Delayed.Long
end

/-!
# Fixed-point normalization for the long comparison

The only parameter of the backward computation is a common upper
bound q/100 for the normalized angle times 3^d / 2^u. All angular costs at a fixed depth coordinate
and remaining length then have the same integer numerator.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Long
open Finset
noncomputable section

def amount (n : ℕ) : ℝ := (n : ℝ) / unit

theorem unit_pos : 0 < (unit : ℝ) := Nat.cast_pos.mpr (by decide)

theorem ceiling (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (n : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n / d))).le

theorem amount_mono : Monotone amount :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) unit_pos.le

private theorem price_eq (x : ℕ) :
    price x =
    let d := if x ≤ 899 then min 435 (909 - x) else 10
    (den d : ℝ) * 2037 ^ (x - 899) / ((num d : ℝ) * 2000 ^ (x - 899)) := by
  have he (d : ℕ) (hd : d ≤ 435) :
      unmarkedWeight d = (num d : ℝ) / den d := unmarkedWeight_early hd
  rw [price]
  split
  · rename_i h
    simp only [he _ (min_le_left _ _), Nat.sub_eq_zero_of_le h,
      pow_zero, mul_one, one_div, inv_div]
  · rename_i h
    simp only [he _ (by decide : 10 ≤ 435), div_pow, div_div_eq_mul_div]
    ring

theorem initial_bound (i : ℕ) : price (350 + i) ≤ amount (initial i) := by
  rw [price_eq, amount, le_div_iff₀ unit_pos, mul_comm, initial]
  let x := 350 + i
  let d := if x ≤ 899 then min 435 (909 - x) else 10
  have h : 0 < num d := unmarkedNum_pos d
  have hh := ceiling (unit * den d * 2037 ^ (x - 899))
    (by positivity : 0 < num d * 2000 ^ (x - 899))
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hh
  refine le_trans ?_ hh
  dsimp only [x, d]
  exact le_of_eq (by ring)

variable {q d M X i u k : ℕ} {t : ℝ}

theorem scale_charge (hX : X = 900 - d + i) (hd : d ≤ 900) (hm : 16 ≤ M)
    (hn : k + M = u + 16) (hq : 700 * t * 3 ^ d ≤ 22 * q * 2 ^ u) (v : ℕ) :
    t * (3 : ℝ) ^ i / 2 ^ k * v ≤
      ((22 * q * v * 3 ^ (X - 900) * 2 ^ (M - 16) : ℕ) : ℝ) /
        ((700 * 3 ^ (900 - X) : ℕ) : ℝ) := by
  have he₁ : (3 : ℝ) ^ i * 3 ^ (900 - X) = 3 ^ d * 3 ^ (X - 900) := by
    rw [← pow_add, ← pow_add, show i + (900 - X) = d + (X - 900) by omega]
  have he₂ : (2 : ℝ) ^ u = 2 ^ k * 2 ^ (M - 16) := by
    rw [← pow_add, show k + (M - 16) = u by omega]
  rw [he₂] at hq
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (700 * t * v / 2 ^ k) * (3 ^ i * 3 ^ (900 - X)) := by ring
    _ = (700 * t * 3 ^ d) * (v * 3 ^ (X - 900) / 2 ^ k) := by rw [he₁]; ring
    _ ≤ (22 * q * ((2 : ℝ) ^ k * 2 ^ (M - 16))) * (v * 3 ^ (X - 900) / 2 ^ k) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by field_simp

theorem premium_bound (hX : X = 900 - d + i) (hd : d ≤ 900) (hm : 16 ≤ M)
    (hn : k + M = u + 16) (hq : 700 * t * 3 ^ d ≤ 22 * q * 2 ^ u) :
    amount (Suffix.base M X) + t * 3 ^ i / 2 ^ k * amount (Suffix.drift M X) ≤
      amount (premium q M X) := by
  have hs := scale_charge hX hd hm hn hq (Suffix.drift M X)
  have h := hs.trans (ceiling _ (by positivity))
  rw [amount, amount, amount, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ unit_pos.le
  rw [premium, Nat.add_assoc, Nat.cast_add]
  exact add_le_add le_rfl h

end
end CollatzLocal.Narrow.Delayed.Long
end

/-!
# The terminal comparison encoded in a backward pass

The selected power of three and the squared cost are both checked by
the same replay that builds the preceding rows. Only the terminal
entry at the required depth coordinate is read.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Long
open Finset Diagonal

variable {q m n x y u : ℕ}

def Through (q m x : ℕ) : Prop :=
  x = vec radix 1024 (graph q m) ∧
  ∀ e ≤ m, test q e (vec radix 1024 (graph q e)) = true

private theorem run_through (h : Through q m x) (hr : run q n m x = (y, true)) :
    Through q (m + n) y := by
  induction n generalizing m x with
  | zero =>
    rw [run, Prod.mk.injEq] at hr
    rw [Nat.add_zero]
    exact hr.1 ▸ h
  | succ n ih =>
    have ht := h.2
    rw [run,h.1,step_eq] at hr
    split at hr
    · rename_i he
      rw [show m + (n + 1) = m + 1 + n by omega]
      refine ih ?_ hr
      refine ⟨rfl, ?_⟩
      intro e h
      rcases eq_or_lt_of_le h with h | h
      · rwa [h]
      exact ht e (by omega)
    cases hr

theorem Recorded.through (h : Recorded q m x) : Through q m x := by
  induction h with
  | first =>
    refine ⟨fields initial, fun e he => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero he
    rfl
  | next d _ ok ih => exact run_through ih ok

theorem Completed.tested (h : Completed q n) (hm : m ≤ n) :
    test q m (vec radix 1024 (graph q m)) = true := by
  obtain ⟨y, hy⟩ := h
  exact hy.through.2 m hm

private theorem weight_bound {d z : ℕ}
    (h : (1000 * z) ^ 2 * (num (d + 9) ^ 2 * max (d + 9) 435 ^ 5) ≤
      (999 * unit) ^ 2 * (den (d + 9) ^ 2 * 435 ^ 5)) :
    delayWeight d * amount z ≤ 0.999 := by
  have hh : (1000 * (z : ℝ)) ^ 2 * (ArcInteger.weightNum (d + 9) : ℝ) ≤
      (999 * (unit : ℝ)) ^ 2 * (ArcInteger.weightDen (d + 9) : ℝ) := by
    exact_mod_cast (show (1000 * z) ^ 2 * ArcInteger.weightNum (d + 9) ≤
      (999 * unit) ^ 2 * ArcInteger.weightDen (d + 9) from h)
  have hu := unit_pos
  have ht : 1000 * (z : ℝ) * delayWeight d ≤ 999 * unit := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ArcInteger.delayWeight_sq, ← mul_div_assoc,
      div_le_iff₀ (Nat.cast_pos.mpr (ArcInteger.weightDen_pos _))]
    exact hh
  rw [amount, ← mul_div_assoc, div_le_iff₀ hu]
  linarith only [ht]

theorem Completed.endpoint (h : Completed q n) (hu : 300 ≤ u) (hv : u ≤ 831)
    (hq : level u = q) (hn : u + 16 ≤ n) :
    100 * 3 ^ depth u ≤ q * 2 ^ u ∧
    delayWeight (depth u) * amount (graph q (u + 16) (550 - depth u)) ≤ 0.999 := by
  have ht := h.tested hn
  rw [test, Nat.add_sub_cancel] at ht
  have he : 316 ≤ u + 16 ∧ u + 16 ≤ 847 ∧ level u = q := by omega
  rw [ite_eq_left he, read_eq (graph_small _ _) (by omega), decide_eq_true_eq] at ht
  exact ⟨ht.1, weight_bound ht.2⟩

end CollatzLocal.Narrow.Delayed.Long
end

/-!
# Backward averaging with an optional Walsh estimate

The packet after any fixed prefix count can be bounded either by
exposing one additional bit or by buying a whole terminal estimate.
All choices leave the original final time unchanged.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed
open Finset Five Five.Marked CollatzPosDens CollatzPosDens.Level.FixedTime
open FourRoute.Harper Binary
noncomputable section

variable {s u k M y : ℕ} {x : ResidueGroup s} {a : ℤ} {t : ℝ}

def mass (M y : ℕ) (x : ResidueGroup s) : ℝ :=
  ∑ l ∈ range (M + 1), ‖entry s M l x‖ * price (y + l)

theorem mass_zero (y : ℕ) (x : ResidueGroup s) : mass 0 y x = price y := by
  simp [mass, entry_initial]

theorem mass_split (k M y : ℕ) (x : ResidueGroup s) :
    mass (k + M) y x ≤ ∑ i ∈ range (k + 1), ‖entry s k i x‖ *
      mass M (y + i) (3 ^ i * (x * 2⁻¹ ^ k)) := by
  have h (j : ℕ) : ‖entry s (k + M) j x‖ ≤
      ∑ i ∈ range (k + 1), ∑ l ∈ range (M + 1),
        if i + l = j then ‖entry s k i x‖ * ‖entry s M l (3 ^ i * (x * 2⁻¹ ^ k))‖
        else 0 := by
    rw [split_entry, conv]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun l _ => ?_)
    split
    · rw [norm_mul]
    · rw [norm_zero]
  rw [mass]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (price_pos _).le).trans_eq ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, mass, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hj : i + l ∈ range (k + M + 1) :=
    mem_range_succ_iff.mpr (Nat.add_le_add (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hl))
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left hj, mul_assoc, Nat.add_assoc y]

theorem mass_step (m y : ℕ) (x : ResidueGroup s) :
    mass (m + 1) y x ≤
      (mass m y (x * 2⁻¹) + mass m (y + 1) (3 * (x * 2⁻¹))) / 2 := by
  have h₀ : ‖entry s 1 0 x‖ = 1 / 2 := by
    rw [entry, packet, show part 1 0 = {[false]} by decide, sum_singleton,
      norm_div, AddChar.norm_apply, pow_one, Complex.norm_ofNat]
  have h₁ : ‖entry s 1 1 x‖ = 1 / 2 := by
    rw [entry, packet, show part 1 1 = {[true]} by decide, sum_singleton,
      norm_div, AddChar.norm_apply, pow_one, Complex.norm_ofNat]
  rw [Nat.add_comm m]
  refine (mass_split ..).trans_eq ?_
  rw [sum_range_succ, sum_range_one, h₀, h₁, pow_zero, one_mul, pow_one, pow_one,
    Nat.add_zero]
  ring

theorem entry_raw (l M : ℕ) (x : ResidueGroup s) : ‖entry s M l x‖ ≤ Swap.p M l := by
  rw [entry, norm_div, norm_pow, Complex.norm_ofNat, Swap.p]
  exact div_le_div_of_nonneg_right (norm_packet_le ..) (by positivity)

theorem Fare.mass_bound {B D : ℝ} (h : Fare M y B D)
    (hn : k + M = u + 16) (hm : 16 ≤ M)
    (hx : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a)
    (ht : |Five.Marked.angle s u a| ≤ t) (i : ℕ) :
    mass M y (3 ^ i * (x * 2⁻¹ ^ k)) ≤ B + (t * 3 ^ i / 2 ^ k) * D := by
  have ht' := (abs_nonneg _).trans ht
  refine le_trans ?_ (h _ ((freq_unit s 16 ha).mul ((Kraw.three_unit _).pow i))
    _ (by positivity))
  refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (le_min (entry_raw ..) ?_)
    (price_pos _).le
  have he := suffix_le hn hm hx ht i l
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he le_rfl).trans
    ((add_comm _ _).le.trans (add_le_add le_rfl (min_le_right _ _))))

end
end CollatzLocal.Narrow.Delayed
end

/-!
# One backward table for many initial skips

Fix the initial comparison depth d. At a prefix of length k with i
ones, use index 550 - d + i in the remaining length M. The same index
and its successor are the two possible children. No choice of the
remaining packet price changes the total number of bits.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Long
open Finset CollatzPosDens Five
noncomputable section

def Fares : Prop :=
  ∀ M x, Suffix.Supported M → 650 ≤ x + M / 2 → x + M / 2 ≤ 920 →
    Fare M x (amount (Suffix.base M x)) (amount (Suffix.drift M x))

private theorem amount_min {x : ℝ} {i j : ℕ}
    (hi : x ≤ amount i) (hj : x ≤ amount j) : x ≤ amount (min i j) := by
  rcases le_total i j with h | h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

private theorem rounded (i j : ℕ) :
    (amount i + amount j) / 2 ≤ amount ((i + j + 1) / 2) := by
  have ht : (i : ℝ) + j ≤ 2 * (((i + j + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show i + j ≤ 2 * ((i + j + 1) / 2) by omega)
  have hp := unit_pos
  unfold amount
  rw [← add_div, div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num)).mpr
    (ht.trans_eq (mul_comm _ _))) hp.le

variable {s u k M d i q : ℕ} {x : ResidueGroup s} {a : ℤ} {t : ℝ}

private theorem index_shift (hd : d ≤ 550) (i : ℕ) :
    350 + (550 - d + i) = 900 - d + i := by omega

theorem backward (H : Fares) (hd : d ≤ 550) (hs : 550 - d + (u + 16) < 1024)
    (hx : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a)
    (ht : |Five.Marked.angle s u a| ≤ t)
    (hq : 700 * t * 3 ^ d ≤ 22 * q * 2 ^ u) (hn : k + M = u + 16) (hi : i ≤ k) :
    mass M (900 - d + i) (3 ^ i * (x * 2⁻¹ ^ k)) ≤
      amount (graph q M (550 - d + i)) := by
  induction M generalizing k i with
  | zero =>
    rw [mass_zero, graph, ← index_shift hd i]
    exact initial_bound _
  | succ M ih =>
    have h' : k + 1 + M = u + 16 := by omega
    have hl := ih (k := k + 1) (i := i) h' (by omega)
    have hr := ih (k := k + 1) (i := i + 1) h' (by omega)
    have h₁ : mass (M + 1) (900 - d + i) (3 ^ i * (x * 2⁻¹ ^ k)) ≤
        amount (average (graph q M) (550 - d + i)) := by
      refine le_trans (mass_step ..) ?_
      rw [mul_assoc (3 ^ i), mul_assoc x, ← pow_succ, ← mul_assoc 3, ← pow_succ',
        Nat.add_assoc (900 - d) i]
      rw [average, adjacent, ite_eq_left (by omega : 550 - d + i + 1 < 1024),
        Nat.add_assoc (550 - d) i]
      exact (div_le_div_of_nonneg_right (add_le_add hl hr) (by norm_num)).trans (rounded _ _)
    rw [graph]
    split
    · rename_i he
      refine amount_min h₁ ?_
      have hm := average_small (graph_small q M) (550 - d + i) (by omega)
      have hu := h₁.trans (amount_mono (Nat.le_sub_one_of_lt hm))
      dsimp only [quote]
      rw [index_shift hd]
      split
      · rename_i hw
        rw [eligible, decide_eq_true_eq] at hw
        rw [event, decide_eq_true_eq] at he
        have hS : Suffix.Supported (M + 1) := he
        have hc := H _ _ hS hw.1 hw.2
        have hM : 16 ≤ M + 1 := by omega
        refine amount_min hu ?_
        exact (hc.mass_bound hn hM hx ha ht i).trans
          (premium_bound rfl (by omega) hM hn hq)
      exact hu
    exact h₁

theorem origin (H : Fares) (hd : d ≤ 550) (hs : 550 - d + (u + 16) < 1024)
    (hx : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a)
    (ht : |Five.Marked.angle s u a| ≤ t) (hq : 700 * t * 3 ^ d ≤ 22 * q * 2 ^ u) :
    mass (u + 16) (900 - d) x ≤ amount (graph q (u + 16) (550 - d)) := by
  simpa only [pow_zero, mul_one, one_mul, Nat.add_zero] using
    backward (k := 0) (M := u + 16) (i := 0) H hd hs hx ha ht hq (Nat.zero_add _) le_rfl

end
end CollatzLocal.Narrow.Delayed.Long
end

/-!
# Averaging the signed coefficients after an angular cut

The additional bits multiply each signed count polynomial by
powers of (1+X)/2. Thus magnitudes at later times have nonnegative
binomial majorants even when the original coefficients are complex.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Finset Five Polynomial
noncomputable section

variable {m i j r t : ℕ} {P Q : ℕ → ℂ} {f : ℕ → ℝ}

private def series {A : Type} [CommRing A] (p k : ℕ → A) (m j : ℕ) :=
  ∑ a ∈ range (m + 1), if a ≤ j then p (j - a) * k a else 0

private theorem twice_series {A : Type} [CommRing A] {k k' : ℕ → A}
    (hk : k (m + 1) = 0)
    (hs : ∀ a, 2 * k' a = k a + if a = 0 then 0 else k (a-1))
    (p : ℕ → A) (j : ℕ) :
    2 * series p k' (m + 1) j =
      series p k m j + if j = 0 then 0 else series p k m (j-1) := by
  have h (a : ℕ) :
      2 * (if a ≤ j then p (j - a) * k' a else 0) =
      (if a ≤ j then p (j - a) * k a else 0) +
      (if a ≤ j then p (j - a) * (if a = 0 then 0 else k (a-1)) else 0) := by
    by_cases he : a ≤ j
    · simp only [ite_eq_left he]
      rw [mul_left_comm, hs, mul_add]
    simp [he]
  rw [series, mul_sum]
  simp_rw [h]
  rw [sum_add_distrib, sum_range_succ, hk]
  simp only [mul_zero, ite_self, add_zero]
  refine congrArg (series p k m j + ·) ?_
  rw [sum_range_succ']
  simp only [Nat.zero_le, ↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero,
    Nat.add_sub_cancel]
  cases j with
  | zero => simp
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero _), series]
    simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

private theorem kernel_end (hi : i + 1 ≤ m) : kernel m i (m + 1) = 0 := by
  have hd (v : ℝ[X]) (hv : v.natDegree ≤ 1) (n : ℕ) : (v ^ n).natDegree ≤ n :=
    (natDegree_pow_le_of_le n hv).trans_eq (Nat.mul_one _)
  have ha : (1 - X : ℝ[X]).natDegree ≤ 1 :=
    natDegree_sub_le _ _ |>.trans (by simp)
  have hb : (1 + X : ℝ[X]).natDegree ≤ 1 :=
    natDegree_add_le _ _ |>.trans (by simp)
  have hl : (((1-X : ℝ[X])^(i + 1))*((1+X)^(m-(i + 1)))).natDegree ≤
      i + 1 + (m-(i + 1)) := natDegree_mul_le.trans (Nat.add_le_add (hd _ ha _) (hd _ hb _))
  rw [kernel, Tilt.D, coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by omega)), mul_zero, zero_div]

private theorem kernel_twice (hi : i + 1 ≤ m) (j : ℕ) :
    2 * kernel (m + 1) i j = kernel m i j + if j = 0 then 0 else kernel m i (j-1) := by
  have he : m + 1 - (i + 1) = m - (i + 1) + 1 := by omega
  have hpoly : (1-X : ℝ[X])^(i + 1)*(1+X)^(m + 1-(i + 1)) =
      (1-X : ℝ[X])^(i + 1)*(1+X)^(m-(i + 1)) +
      (1-X : ℝ[X])^(i + 1)*(1+X)^(m-(i + 1))*X := by
    rw [he,pow_succ (1 + X : ℝ[X]),← mul_assoc,mul_add,mul_one]
  simp only [kernel, Tilt.D, hpoly, coeff_add, pow_succ (2 : ℝ) m]
  cases j with
  | zero =>
    simp only [coeff_mul_X_zero, ↓reduceIte, add_zero]
    ring
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, coeff_mul_X, Nat.add_sub_cancel]
    ring

theorem twice_mixed (hi : i + 1 ≤ m) (P : ℕ → ℂ) (j : ℕ) :
    2 * mixed P (m + 1) i j =
      mixed P m i j + if j = 0 then 0 else mixed P m i (j-1) := by
  refine twice_series (k := fun a => (kernel m i a : ℂ))
    (k' := fun a => (kernel (m + 1) i a : ℂ)) ?_ ?_ P j
  · rw [kernel_end hi, Complex.ofReal_zero]
  intro a
  have h := congrArg Complex.ofReal (kernel_twice hi a)
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
    apply_ite Complex.ofReal, Complex.ofReal_zero] using h

theorem twice_avg (f : ℕ → ℝ) (r j : ℕ) :
    2 * avg f (r + 1) j = avg f r j + if j = 0 then 0 else avg f r (j-1) := by
  refine twice_series (k := Swap.p r) (k' := Swap.p (r + 1)) ?_ ?_ f j
  · rw [Swap.p, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
  intro a
  cases a with
  | zero => simp [Swap.p, pow_succ]
  | succ a =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Swap.p, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

theorem mixed_avg (hi : i < 16) (hc : ∀ j, ‖mixed P 16 i j‖ ≤ f j) (r j : ℕ) :
    ‖mixed P (16 + r) i j‖ ≤ avg f r j := by
  induction r generalizing j with
  | zero => simpa [avg, Swap.p] using hc j
  | succ r ih =>
    apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
    rw [twice_avg, ← Complex.norm_ofNat (n := 2), ← norm_mul,
      Nat.add_succ, twice_mixed (by omega : i + 1 ≤ 16 + r)]
    refine (norm_add_le _ _).trans (add_le_add (ih j) ?_)
    split
    · exact norm_zero.le
    exact ih _

theorem mixed_blend (P Q : ℕ → ℂ) (p : ℝ) (M i j : ℕ) :
    mixed (fun k => blend p (P k) (Q k)) M i j =
      blend p (mixed P M i j) (mixed Q M i j) := by
  simp only [mixed, blend, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split <;> ring

end
end CollatzLocal.Narrow.Delayed.Window
end

/-!
# Weighted bounds from an approximate prefix

The approximation error is paid at the full unsigned binomial price.
For the approximate prefix itself the signed convolutions are retained,
and only the phase replacement in the suffix needs a further charge.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Finset CollatzPosDens Five Five.Marked
noncomputable section

variable {q h l s t m r i n u : ℕ} {a : ℤ} {b : ZMod (2 ^ 16)}
variable {P : ℕ → ℂ} {w : ℕ → ℝ} {x : ResidueGroup s} {e : Envelope}

structure Enclosed (e : Envelope) (t : ℕ) (x : ResidueGroup s) (P : ℕ → ℂ) : Prop where
  zero : ∀ j, t < j → P j = 0
  raw : ∀ j ≤ t, ‖P j‖ ≤ normAt e.raw j
  error : ∀ j ≤ t, ‖entry s t j x - P j‖ ≤ normAt e.err j
  mode : ∀ i < 16, ∀ j, ‖mixed P 16 i j‖ ≤ scaleAt (e.mode i) j

theorem weight_pos (d j : ℕ) : 0 < weight d j := by
  refine mul_pos (delayWeight_pos _) ?_
  split
  · exact price_pos _
  exact shortPrice_pos _

private theorem flex_bound (hn : n ≤ 400) (hi : i < 16) (hb : IsUnit b)
    {F : ℕ → ℝ} {S Q T : ℝ} (hf : ∀ j ≤ n, 0 ≤ F j)
    (hs : ∑ j ∈ range (n + 1), F j ≤ S) (hq : ∑ j ∈ range (n + 1), F j ^ 2 ≤ Q)
    (ht : ∀ j ≤ n, F j ≤ T) :
    ∑ j ∈ range (n + 1), ‖Kraw.U 15 i (b * 3 ^ j)‖ * F j ≤ flex n i S Q T := by
  rw [flex]
  split
  · exact orbit_cost hi (by assumption) hb hf hs hq ht
  have he := (Orbit.verified.bound.mono hn) b hb i (by omega)
  have hp : 0 ≤ Orbit.energy i := (sum_nonneg fun _ _ => sq_nonneg _).trans he
  exact Real.le_sqrt_of_sq_le
    ((sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun j => ‖Kraw.U 15 i (b * 3 ^ j)‖) F).trans
      (mul_le_mul he hq (sum_nonneg fun _ _ => sq_nonneg _) hp))

private theorem approximate (hp : Enclosed e t x P) (hn : t + m = u + 16)
    (hm : 16 ≤ m) (hx : x = 2^u * (a : ResidueGroup s))
    (ht : |Five.Marked.angle s u a| ≤ angleCap h l) (j : ℕ) :
    ‖entry s (t + m) j x - conv P t m (dyadic m (freq s 16 a)) j‖ ≤
      ∑ k ∈ range (t + 1), ∑ v ∈ range (m + 1), if k + v=j then
        normAt e.raw k * drift (angleCap h l) t m k v + normAt e.err k * Swap.p m v
      else 0 := by
  rw [split_entry, conv, conv, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
  split
  · let U := entry s m v (3 ^ k * (x * 2⁻¹ ^ t))
    let V := dyadic m (freq s 16 a) k v
    have hs : ‖U - V‖ ≤ _ := suffix_le hn hm hx ht k v
    have h₁ := mul_le_mul (hp.raw k (mem_range_succ_iff.mp hk)) hs (norm_nonneg _)
      ((norm_nonneg _).trans (hp.raw k (mem_range_succ_iff.mp hk)))
    have h₂ := mul_le_mul (hp.error k (mem_range_succ_iff.mp hk)) (entry_raw v m _)
      (norm_nonneg U) ((norm_nonneg _).trans (hp.error k (mem_range_succ_iff.mp hk)))
    rw [show entry s t k x * U - P k * V =
      P k * (U - V) + (entry s t k x - P k) * U by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add h₁ h₂
  simp

private theorem sum_indicator (t m : ℕ) (V : ℕ → ℕ → ℝ) (w : ℕ → ℝ) :
    (∑ j ∈ range (t + m + 1), (∑ k ∈ range (t + 1), ∑ v ∈ range (m + 1),
      if k + v = j then V k v else 0) * w j) =
    ∑ k ∈ range (t + 1), ∑ v ∈ range (m + 1), V k v * w (k + v) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  have hj : k + v ∈ range (t + m + 1) :=
    mem_range_succ_iff.mpr (Nat.add_le_add (mem_range_succ_iff.mp hk) (mem_range_succ_iff.mp hv))
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left hj]

private theorem aggregate (hp : Enclosed e t x P) (hn : t + m = u + 16)
    (hm : 16 ≤ m) (hx : x = 2^u * (a : ResidueGroup s)) (ha : Odd a)
    (ht : |Five.Marked.angle s u a| ≤ angleCap h l)
    (hw : ∀ j ≤ t + m, 0 ≤ w j) :
    ∑ j ∈ range (t + m + 1), ‖entry s (t + m) j x‖ * w j ≤
      (∑ i ∈ range 16, ∑ j ∈ range (t + m + 1), ‖Kraw.U 15 i (freq s 16 a * 3 ^ j)‖ *
        (‖mixed P m i j‖ * w j)) +
      (∑ k ∈ range (t + 1), normAt e.raw k *
        ∑ v ∈ range (m + 1), drift (angleCap h l) t m k v * w (k + v)) +
      (∑ k ∈ range (t + 1), normAt e.err k *
        ∑ v ∈ range (m + 1), Swap.p m v * w (k + v)) := by
  have he (j : ℕ) : ‖conv P t m (dyadic m (freq s 16 a)) j‖ ≤
      ∑ i ∈ range 16, ‖Kraw.U 15 i (freq s 16 a * 3 ^ j)‖ * ‖mixed P m i j‖ := by
    rw [dyadic_eq hp.zero hm (freq_unit s 16 ha)]
    simpa only [norm_mul] using norm_sum_le (range 16)
      (fun i => Kraw.U 15 i (freq s 16 a * 3 ^ j) * mixed P m i j)
  refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    ((norm_le_norm_sub_add _ _).trans (add_le_add (approximate hp hn hm hx ht j) (he j)))
    (hw _ (mem_range_succ_iff.mp hj))).trans_eq ?_
  simp only [add_mul, sum_add_distrib]
  rw [sum_indicator, add_comm, add_assoc]
  congr 1
  · simp only [sum_mul, mul_assoc]
    rw [sum_comm]
  simp only [add_mul, sum_add_distrib, mul_sum, mul_assoc]

private theorem charge_price (_hs : 41 ≤ s) (hu : s ≤ 525) {d : ℕ} (hd : 41 ≤ d)
    (hds : d ≤ s) (hw : ∀ j ≤ n, weight d j ≤ w j) (x : ResidueGroup s) :
    ∑ j ∈ range (n + 1), delayCharge x n j ≤ ∑ j ∈ range (n + 1), ‖entry s n j x‖ * w j := by
  refine sum_le_sum fun j hj => ?_
  rw [ArcInteger.delayCharge_eq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_trans ?_ (hw _ (mem_range_succ_iff.mp hj))
  split
  · rename_i hj'
    rw [weight]
    split
    · exact tariff (by assumption) hds hu hj'
    exact tariff_short hd hds hu hj'
  exact (weight_pos ..).le

theorem Invoice.close (H : Invoice e q h l t r) (hp : Enclosed e t x P)
    (hs : 41 ≤ s) (hu : s ≤ 525) (hn : t + r + 16 ≤ 400) (hd : depth q (t + r) ≤ s)
    (hx : x = 2^(t + r) * (a : ResidueGroup s)) (ha : Odd a)
    (ht : |Five.Marked.angle s (t + r) a| ≤ angleCap h l) :
    ∑ j ∈ range (t + r + 16 + 1), delayCharge x (t + r + 16) j ≤ 0.999 := by
  obtain ⟨w,S,Q,T,hw,hs',hq,ht',H⟩ := H
  have hw' (j : ℕ) (hj : j ≤ t + (16 + r)) : 0 ≤ w j :=
    (weight_pos _ _).le.trans (hw j hj)
  rw [show t + r + 16 = t + (16 + r) by omega]
  refine (charge_price hs hu (le_max_left _ _) hd hw x).trans ?_
  refine (aggregate hp (by omega : t + (16 + r) = t + r + 16) (by omega) hx ha ht hw').trans ?_
  refine le_trans ?_ H
  refine add_le_add (add_le_add (sum_le_sum fun i hi => ?_) le_rfl) le_rfl
  have hi' := mem_range.mp hi
  have hf (j : ℕ) : ‖mixed P (16 + r) i j‖ ≤ avg (scaleAt (e.mode i)) r j :=
    mixed_avg hi' (hp.mode i hi') r j
  have hpos (j : ℕ) (hj : j ≤ t + (16 + r)) : 0 ≤ avg (scaleAt (e.mode i)) r j * w j :=
    mul_nonneg ((norm_nonneg _).trans (hf j)) (hw' j hj)
  refine le_trans ?_ (flex_bound (by omega : t + (16 + r) ≤ 400) hi' (freq_unit s 16 ha)
    hpos (hs' i hi') (hq i hi') (ht' i hi'))
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hf j) (hw' j (mem_range_succ_iff.mp hj))) (norm_nonneg _)

end
end CollatzLocal.Narrow.Delayed.Window
end

/-!
# Two real rows of a moving window

Coefficients beyond the retained 64 entries are replaced by zero.
At such a deletion the unsigned binomial mass of that count bounds
the entire error, regardless of the preceding angular calculation.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Trace (inside lo)
open Short (State D)

abbrev Point := Column.Pair ℤ

def empty : Point := ⟨0,0⟩

def back {A : Type} (z : A) (f : ℕ → A) (j : ℕ) :=
  if j = 0 then z else f (j-1)

def path (i l : ℕ) : ℕ → ℕ → Point
  | 0, j => if j = 0 then ⟨D,0⟩ else empty
  | t + 1, j =>
    if inside t j then Column.child (path i l t j) (back empty (path i l t) j)
      (Short.phase i l t (j-1))
    else empty

def edge (t j : ℕ) : ℕ := if j ≤ t then D * t.choose j / 2^t + 1 else 0

def quad (x y : ℕ) : ℕ := min (2*D) (D*x*x/(8*y*y) + 1)
def linear (x y : ℕ) : ℕ := min (D/2) (D*x/(4*y) + 1)

def roundedChord (x y v w : ℕ) : ℕ :=
  min (2*v) ((quad x y * v + linear x y * w)/D + 1)

def amount (l t k a b v w : ℕ) : ℕ :=
  (a + b + roundedChord (44*3^k) (7*2^(l + t + 1)) v w + 32*v/D + 6)/2

def rise (z y : Point) := max (Column.length z) (Column.length y)
def gap (z y : Point) := Column.length ⟨y.x - z.x,y.y - z.y⟩

def loss (i l : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, j =>
    if inside t j then
      let b := back empty (path i l t) j
      let c := back empty (path (i + 1) l t) j
      amount l t (j-1) (loss i l t j) (back 0 (loss i l t) j) (rise b c) (gap b c)
    else edge (t + 1) j

def sample (i l t j : ℕ) : State :=
  ⟨path i l t j,path (i + 1) l t j,loss i l t j⟩

variable {i l t j : ℕ}

theorem path_above (hi : t < j) : path i l t j = empty := by
  induction t generalizing j with
  | zero => rw [path, ite_eq_right (by omega)]
  | succ t ih =>
    rw [path]
    split
    · rw [back, ite_eq_right (by omega), ih (by omega), ih (by omega)]
      simp [empty, Column.child, Column.multiply, Column.roundedComponent]
    rfl

theorem path_out (hi : j < lo t ∨ lo t + 64 ≤ j) : path i l t j = empty := by
  cases t with
  | zero =>
    rw [Trace.lo_zero] at hi
    rw [path, ite_eq_right (by omega)]
  | succ t =>
    rw [path, ite_eq_right]
    simp only [inside, decide_eq_true_eq]
    omega

theorem loss_out (hi : j < lo t ∨ lo t + 64 ≤ j) : loss i l t j = edge t j := by
  cases t with
  | zero =>
    rw [Trace.lo_zero] at hi
    rw [loss, edge, ite_eq_right (by omega)]
  | succ t =>
    rw [loss, ite_eq_right]
    simp only [inside, decide_eq_true_eq]
    omega

private theorem linear_up (x y : ℕ) (hy : 0 < y) :
    D * (2 * min (2*y) x * y) ≤ 8*y*y*linear x y := by
  rw [linear]
  rcases le_total (D/2) (D*x/(4*y) + 1) with h|h
  · rw [min_eq_left h]
    refine (Nat.mul_le_mul_left D (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (min_le_left _ _)))).trans_eq ?_
    norm_num [D,ArcInteger.R48]
    ring
  rw [min_eq_right h]
  have hc := (Nat.lt_mul_div_succ (D*x) (by omega : 0 < 4*y)).le
  refine (Nat.mul_le_mul_left D (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (min_le_right _ _)))).trans ?_
  calc
    _ = (D*x)*(2*y) := by ring
    _ ≤ (4*y*(D*x/(4*y) + 1)) * (2*y) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

theorem chord_le (x y v w : ℕ) (hy : 0 < y) :
    Short.chord x y v w ≤ roundedChord x y v w := by
  have hd : 0 < D := by decide
  rw [Short.chord,roundedChord]
  refine le_min (min_le_left _ _) ?_
  rcases le_total (2*D) (D*x*x/(8*y*y) + 1) with h|h
  · rw [quad,min_eq_left h]
    refine (min_le_left _ _).trans (Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr ?_))
    exact (show 2*v*D = 2*D*v by ring).le.trans (Nat.le_add_right _ _)
  have he := (Nat.lt_mul_div_succ (D*x*x) (by positivity : 0 < 8*y*y)).le
  rw [quad,min_eq_right h]
  refine (min_le_right _ _).trans (Nat.add_le_add_right ?_ _)
  apply (Nat.le_div_iff_mul_le hd).mpr
  have hf := Nat.div_mul_le_self (x*x*v + 2*min (2*y) x*y*w) (8*y*y)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 8*y*y)
  refine (show (x*x*v + 2*min (2*y) x*y*w)/(8*y*y)*D*(8*y*y) =
    (x*x*v + 2*min (2*y) x*y*w)/(8*y*y)*(8*y*y)*D by ring).le.trans ?_
  refine (Nat.mul_le_mul_right _ hf).trans ?_
  calc
    _ = D*x*x*v + D*(2*min (2*y) x*y)*w := by ring
    _ ≤ 8*y*y*(D*x*x/(8*y*y) + 1)*v + 8*y*y*linear x y*w :=
      Nat.add_le_add (Nat.mul_le_mul_right _ he) (Nat.mul_le_mul_right _ (linear_up x y hy))
    _ = _ := by ring

end CollatzLocal.Narrow.Delayed.Window
end
