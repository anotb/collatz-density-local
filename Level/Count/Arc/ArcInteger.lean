module

public import Level.Five.BabyNorm
public import Level.Count.Arc.ArcCombined
public import Level.Count.Power.PowerPoint
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite integer residuals for the clock

Use M units per row coefficient and R per rotation. A charged child may
be deleted, in which case its two parents suffice for the estimate.
Otherwise test the squared norm of the full integer residual before
division by 2 M R.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ArcInteger
open Finset Five.Baby

abbrev Row := ℕ → ℕ → Point

def left (a : Row) (t j : ℕ) := if j ≤ t then a t j else origin
def right (a : Row) (t j : ℕ) := if j = 0 then origin else a t (j-1)

def Valid (p : Point) : Prop := Inside p.x p.y p.b

def Near (R : ℕ) (a b z c : Point) (e : ℕ) : Prop :=
  Inside (R*a.x + (b.x*z.x - b.y*z.y) - 2*(R : ℤ)*c.x)
    (R*a.y + (b.x*z.y + b.y*z.x) - 2*(R : ℤ)*c.y) e

def Paid (R : ℕ) (a b z c : Point) (v p : ℕ) : Prop :=
  a.b + b.b + 2*c.b ≤ 2*p ∨
    (Near R a b z c (4*R) ∧ 4*R + b.b*v ≤ 2*R*p)

instance (p : Point) : Decidable (Valid p) := by unfold Valid; infer_instance
instance (R : ℕ) (a b z c : Point) (e : ℕ) : Decidable (Near R a b z c e) := by
  unfold Near
  infer_instance
instance (R : ℕ) (a b z c : Point) (v p : ℕ) : Decidable (Paid R a b z c v p) := by
  unfold Paid
  infer_instance

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally, ih, sum_range_succ]

def debit (n : ℕ) (a : Row) (p : ℕ → ℕ → ℕ) (w : ℕ → ℕ) : ℕ :=
  tally (fun j => (a n j).b * w j) (n+1) +
  tally (fun t => tally (fun j => p t j * w j) (t+2)) n

noncomputable section
variable {M R n t j : ℕ} {A Z : Row} {a b z c : Point} {v e p : ℕ}

def value (M : ℕ) (p : Point) : ℂ := coord p.x p.y / M

theorem valid_origin : Valid origin := by decide +kernel

@[simp] theorem value_origin (M : ℕ) : value M origin = 0 := by
  simp [value, origin, coord]

theorem Valid.norm (h : Valid a) (M : ℕ) : ‖value M a‖ ≤ (a.b : ℝ) / M := by
  rw [value, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (Inside.norm h) (by positivity)

theorem Near.bound (h : Near R a b z c e) (hM : 0 < M) (hR : 0 < R) :
    ‖value M a / 2 + value M b * value R z / 2 - value M c‖ ≤
      (e : ℝ) / (2*M*R) := by
  have he : coord (R*a.x + (b.x*z.x - b.y*z.y) - 2*(R : ℤ)*c.x)
      (R*a.y + (b.x*z.y + b.y*z.x) - 2*(R : ℤ)*c.y) =
      (R : ℂ) * coord a.x a.y + coord b.x b.y * coord z.x z.y -
        2 * R * coord c.x c.y := by
    unfold coord
    push_cast
    linear_combination -(b.y : ℂ) * z.y * Complex.I_sq
  have hn := Inside.norm h
  rw [he] at hn
  have ha : value M a / 2 + value M b * value R z / 2 - value M c =
      ((R : ℂ) * coord a.x a.y + coord b.x b.y * coord z.x z.y -
        2 * R * coord c.x c.y) / (2*M*R) := by
    have hmc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have hrc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    unfold value
    field_simp
    <;> ring
  rw [ha, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right hn (by positivity)

theorem fee_bound (hM : 0 < M) (hR : 0 < R)
    (ha : ∀ i ≤ n, ∀ j ≤ i, Valid (A i j))
    (ht : t < n) (hj : j ≤ t+1) {E : ℕ → ℕ → ℝ}
    (hv : E t (j-1) ≤ (v : ℝ) / R)
    (hp : Paid R (left A t j) (right A t j) (Z t (j-1)) (A (t+1) j) v p) :
    fee (fun i k => value M (A i k)) (fun i k => value R (Z i k)) E t j ≤
      (p : ℝ) / M := by
  have hl : Valid (left A t j) := by
    rw [left]
    split
    · exact ha _ ht.le _ (by assumption)
    · exact valid_origin
  have hr : Valid (right A t j) := by
    rw [right]
    split
    · exact valid_origin
    · exact ha _ ht.le _ (by omega)
  have hc := ha _ ht _ hj
  rw [fee]
  rcases hp with hp | ⟨hres,hp⟩
  · refine min_le_of_left_le ?_
    have he : directFee (fun i k => value M (A i k)) t j =
        ‖value M (left A t j)‖ / 2 + ‖value M (right A t j)‖ / 2 +
          ‖value M (A (t+1) j)‖ := by
      unfold directFee left right
      split_ifs <;> simp
    rw [he]
    refine le_trans (add_le_add (add_le_add
      (div_le_div_of_nonneg_right (hl.norm M) (by norm_num : (0 : ℝ) ≤ 2))
      (div_le_div_of_nonneg_right (hr.norm M) (by norm_num : (0 : ℝ) ≤ 2)))
      (hc.norm M)) ?_
    have hb : ((left A t j).b : ℝ) + (right A t j).b + 2*(A (t+1) j).b ≤ 2*p :=
      by exact_mod_cast hp
    field_simp
    linarith only [hb]
  refine min_le_of_right_le ?_
  have he : approxPush (fun i k => value M (A i k)) (fun i k => value R (Z i k)) t j =
      value M (left A t j) / 2 + value M (right A t j) * value R (Z t (j-1)) / 2 := by
    unfold approxPush left right
    split_ifs <;> simp
  have hv' : (if j = 0 then 0 else ‖value M (A t (j-1))‖ * E t (j-1) / 2) ≤
      ((right A t j).b : ℝ) / M * ((v : ℝ) / R) / 2 := by
    by_cases hz : j = 0
    · rw [ite_eq_left hz]
      positivity
    rw [ite_eq_right hz]
    have hn : ‖value M (A t (j-1))‖ ≤ ((right A t j).b : ℝ) / M := by
      simpa only [right, ite_eq_right hz] using hr.norm M
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hn (by positivity))) (by norm_num)
  rw [he]
  refine (add_le_add (hres.bound hM hR) hv').trans ?_
  have hb : 4*(R : ℝ) + (right A t j).b*v ≤ 2*(R : ℝ)*p := by exact_mod_cast hp
  push_cast
  field_simp
  linarith only [hb]

theorem account {K : ℕ} {C : ℝ} {P : ℕ → ℝ}
    (hC : 0 < C) (hM : 0 < M) (hK : 0 < K)
    {w : ℕ → ℕ} (hp : ∀ j ≤ n, 0 ≤ P j) (hw : ∀ j ≤ n, P j ≤ (w j : ℝ) / K * C)
    {F : ℕ → ℕ → ℝ} {q : ℕ → ℕ → ℕ}
    (hc : ∀ j ≤ n, Valid (A n j))
    (hf : ∀ t < n, ∀ j ≤ t+1, F t j ≤ (q t j : ℝ) / M) :
    (∑ j ∈ range (n+1), ‖value M (A n j)‖ * P j) +
      ∑ t ∈ range n, ∑ j ∈ range (t+2), F t j * P j ≤
        (debit n A q w : ℝ) * (C / (M*K)) := by
  have hterm (j : ℕ) (hj : j ≤ n) (x : ℝ) (b : ℕ) (hx : x ≤ (b : ℝ) / M) :
      x * P j ≤ ((b*w j : ℕ) : ℝ) * (C / (M*K)) := by
    refine (mul_le_mul hx (hw j hj) (hp j hj) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul]
    ring
  simp only [debit, tally_eq, Nat.cast_add, Nat.cast_sum, add_mul, sum_mul]
  refine add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun t ht =>
    sum_le_sum fun j hj => ?_)
  · have h := mem_range_succ_iff.mp hj
    exact hterm _ h _ _ ((hc _ h).norm _)
  · have ht' := mem_range.mp ht
    have hj' := mem_range_succ_iff.mp hj
    exact hterm _ (hj'.trans ht') _ _ (hf t ht' j hj')

theorem tested {s u b K : ℕ} {θ r : ℝ} {w : ℕ → ℕ}
    {q v : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ}
    (hM : 0 < M) (hR : 0 < R) (hK : 0 < K)
    (hn : n ≤ u + 17) (hstart : (A 0 0).x = M ∧ (A 0 0).y = 0)
    (ha : ∀ i ≤ n, ∀ j ≤ i, Valid (A i j))
    (hmid : ∀ t < n, ∀ j ≤ t, ‖circle (angle θ u b t j) - value R (Z t j)‖ ≤ err t j)
    (hv : ∀ t < n, ∀ j ≤ t, variation r t j + err t j ≤ (v t j : ℝ) / R)
    (hq : ∀ t < n, ∀ j ≤ t+1, Paid R (left A t j) (right A t j)
      (Z t (j-1)) (A (t+1) j) (v t (j-1)) (q t j))
    (hw : ∀ j ≤ n, arcPrice steepBound 1.0625 s j ≤ (w j : ℝ) / K * steepBound s)
    (hb : (debit n A q w : ℝ) ≤ skipDiscount u * (M*K)) :
    Tested s u b θ r := by
  refine ⟨⟨n, fun i j => value M (A i j), fun i j => value R (Z i j), err,
    ?_, hn, hmid, ?_⟩⟩
  · have hne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    simp [value, coord, hstart.1, hstart.2, hne]
  have hp (j : ℕ) (_ : j ≤ n) : 0 ≤ arcPrice steepBound 1.0625 s j := by
    rw [arcPrice]
    split
    · exact (steep_pos _).le
    · positivity
  have hs := steep_pos s
  refine le_trans (account (q := q) (F := fee (fun i j => value M (A i j))
    (fun i j => value R (Z i j)) (fun i j => variation r i j + err i j))
    hs hM hK hp hw (ha n le_rfl) ?_) ?_
  · intro t ht j hj
    exact fee_bound hM hR ha ht hj (hv t ht (j-1) (by omega)) (hq t ht j hj)
  · refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
    field_simp

end
end CollatzLocal.Narrow.ArcInteger
end

/-!
# A 48-bit phase test from the 16-bit dyadic table

Split a rational turn into a multiple of 1/65536 and a positive
remainder. On the latter the cubic Taylor polynomial is accurate to
one unit in 2^48. The final comparison uses one squared integer norm.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ArcInteger
open Finset Five.Baby Orbit
open scoped Real

def R48 : ℕ := 2^48

def fineAngle (f d : ℕ) : ℕ :=
  62831853071795864 * R48 * f / (10^16 * 65536 * d)

def polyX (x : ℕ) : ℤ := 6*(R48 : ℤ)^3 - 3*R48*(x : ℤ)^2
def polyY (x : ℕ) : ℤ := 6*(R48 : ℤ)^2*x - (x : ℤ)^3
def polyD : ℕ := 6*R48^3

def Round (h : Pair) (x : ℕ) (z : Point) : Prop :=
  Inside (R48 * (h.x * polyX x - h.y * polyY x) - (polyD * scale : ℕ) * z.x)
    (R48 * (h.x * polyY x + h.y * polyX x) - (polyD * scale : ℕ) * z.y)
    (25 * polyD * scale)

def Rotation (m d : ℕ) (z : Point) : Prop :=
  Round (phaseAt (m * 65536 / d % 65536)) (fineAngle (m * 65536 % d) d) z

instance (h : Pair) (x : ℕ) (z : Point) : Decidable (Round h x z) := by
  unfold Round; infer_instance

instance (m d : ℕ) (z : Point) : Decidable (Rotation m d z) := by
  unfold Rotation; infer_instance

noncomputable section

theorem r48_pos : (0 : ℝ) < R48 := by norm_num [R48]
theorem r48_ne : (R48 : ℂ) ≠ 0 := by norm_num [R48]

def cubic (x : ℕ) : ℂ := coord (polyX x) (polyY x) / polyD

theorem Round.bound {h : Pair} {x : ℕ} {z : Point} (hc : Round h x z) :
    ‖h.val * cubic x - value R48 z‖ ≤ 25 / (R48 : ℝ) := by
  have he : coord
      (R48 * (h.x * polyX x - h.y * polyY x) - (polyD * scale : ℕ) * z.x)
      (R48 * (h.x * polyY x + h.y * polyX x) - (polyD * scale : ℕ) * z.y) =
      (R48 : ℂ) * (coord h.x h.y * coord (polyX x) (polyY x)) -
        polyD * (scale : ℂ) * coord z.x z.y := by
    unfold coord
    push_cast
    linear_combination -(R48 : ℂ) * h.y * polyY x * Complex.I_sq
  have hn := Inside.norm hc
  rw [he] at hn
  have hr := r48_ne
  have hs := Pair.scale_ne
  have hd : (polyD : ℂ) ≠ 0 := by norm_num [polyD, R48]
  have ha : h.val * cubic x - value R48 z =
      ((R48 : ℂ) * (coord h.x h.y * coord (polyX x) (polyY x)) -
        polyD * (scale : ℂ) * coord z.x z.y) / (polyD * (scale : ℂ) * R48) := by
    unfold cubic Pair.val value
    field_simp
    <;> ring
  rw [ha, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right hn (by positivity)).trans_eq ?_
  norm_num [polyD, scale, R48]

theorem cubic_eq (x : ℕ) :
    cubic x = ∑ m ∈ range 4, (Complex.I * ((x : ℂ) / R48)) ^ m / m.factorial := by
  simp only [cubic, coord, polyX, polyY, polyD, sum_range_succ, sum_range_zero,
    mul_pow, Complex.I_sq, Complex.I_pow_three]
  norm_num [Nat.factorial, Complex.I_sq, Complex.I_pow_three]
  have hr := r48_ne
  field_simp
  <;> ring

theorem cubic_close {x : ℕ} (hx : (x : ℝ) / R48 ≤ 1/10000) :
    ‖circle ((x : ℝ) / R48) - cubic x‖ ≤ 1 / (R48 : ℝ) := by
  have hn : ‖Complex.I * ((x : ℂ) / R48)‖ = (x : ℝ) / R48 := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rw [circle, cubic_eq, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  refine (Complex.exp_bound (n := 4) (by rw [hn]; exact hx.trans (by norm_num))
    (by decide)).trans ?_
  rw [hn]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx 4) (by positivity)).trans ?_
  norm_num [Nat.factorial, R48]

theorem fineAngle_close {f d : ℕ} (hf : f < d) :
    (fineAngle f d : ℝ) / R48 ≤ 1/10000 ∧
    |2 * π * f / (65536 * d) - (fineAngle f d : ℝ) / R48| ≤ 2 / (R48 : ℝ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hfd : (f : ℝ) ≤ d := by exact_mod_cast hf.le
  have h : fineAngle f d * (10^16 * 65536 * d) ≤ 62831853071795864 * R48 * f :=
    Nat.div_mul_le_self _ _
  have hh : 62831853071795864 * R48 * f < (fineAngle f d + 1) * (10^16 * 65536 * d) :=
    by
      rw [Nat.mul_comm (fineAngle f d + 1)]
      have hd' : 0 < d := by omega
      exact Nat.lt_mul_div_succ _ (by positivity)
  have hl : (fineAngle f d : ℝ) * (10^16 * 65536 * d) ≤
      62831853071795864 * (R48 : ℝ) * f := by exact_mod_cast h
  have hu : 62831853071795864 * (R48 : ℝ) * f <
      ((fineAngle f d : ℝ) + 1) * (10^16 * 65536 * d) := by exact_mod_cast hh
  have h₁ := mul_le_mul_of_nonneg_right Real.pi_gt_d20.le
    (by positivity : (0 : ℝ) ≤ f)
  have h₂ := mul_le_mul_of_nonneg_right Real.pi_lt_d20.le
    (by positivity : (0 : ℝ) ≤ f)
  norm_num only [R48, Nat.cast_pow, Nat.cast_ofNat] at hl hu ⊢
  constructor
  · apply le_of_mul_le_mul_right _ hd
    linarith only [hl,hfd,hd]
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [h₁,h₂,hl,hu,hd,hfd]

theorem circle_split {m d : ℕ} (hd : 0 < d) :
    circle (2 * π * m / d) =
      chi (m * 65536 / d % 65536) *
      circle (2 * π * ((m * 65536 % d : ℕ) : ℝ) / (65536 * d)) := by
  let q := m * 65536 / d
  let f := m * 65536 % d
  have hh : (q : ℂ) * d + f = m * 65536 := by
    exact_mod_cast (Nat.div_add_mod' (m * 65536) d)
  have he : chi (q % 65536) = Complex.exp (2 * π * Complex.I * q / 65536) := by
    have ht := ZMod.stdAddChar_coe (N := 2^16) (q : ℤ)
    rw [chi, show 65536 = (2 : ℕ)^16 by decide, ZMod.natCast_mod]
    push_cast at ht ⊢
    norm_num at ht ⊢
    exact ht
  rw [he, circle, circle, ← Complex.exp_add]
  congr 1
  push_cast
  change Complex.I * (2 * (π : ℂ) * m / d) =
    2 * π * Complex.I * q / 65536 + Complex.I * (2 * π * f / (65536 * d))
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm : (m : ℂ) = (q * (d : ℂ) + f) / 65536 := by
    rw [hh]
    field_simp
  rw [hm]
  field_simp
  <;> ring

theorem Rotation.bound {m d : ℕ} {z : Point} (h : Rotation m d z) (hd : 0 < d) :
    ‖circle (2 * π * m / d) - value R48 z‖ ≤ 32 / (R48 : ℝ) := by
  let q := m * 65536 / d % 65536
  let f := m * 65536 % d
  let x := fineAngle f d
  let t := 2 * π * f / (65536 * d)
  have hq : q < 65536 := Nat.mod_lt _ (by decide)
  have hh := phaseAt_error hq
  obtain ⟨hx, hδ⟩ := fineAngle_close (show f < d from Nat.mod_lt _ hd)
  have ht : ‖circle t - cubic x‖ ≤ 3 / (R48 : ℝ) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (circle ((x : ℝ)/R48)) _).trans ?_
    refine (add_le_add ((circle_sub_le _ _).trans hδ) (cubic_close hx)).trans ?_
    norm_num [R48]
  have hp : ‖(phaseAt q).val‖ ≤ 1.01 := by
    refine (norm_le_norm_sub_add _ (chi q)).trans ?_
    rw [norm_sub_rev, chi_unit]
    exact (add_le_add hh le_rfl).trans (by norm_num [scale])
  rw [circle_split hd]
  change ‖chi q * circle t - value R48 z‖ ≤ _
  have hv : ‖chi q * circle t - (phaseAt q).val * cubic x‖ ≤
      400000 / (scale : ℝ) + 1.01 * (3 / (R48 : ℝ)) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((phaseAt q).val * circle t) _).trans ?_
    have hu : ‖circle t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, hu, mul_one]
    exact add_le_add hh (mul_le_mul hp ht (norm_nonneg _) (by norm_num))
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((phaseAt q).val * cubic x) _).trans ?_
  refine (add_le_add hv (Round.bound h)).trans ?_
  norm_num [R48, scale]

theorem midpoint {l d : ℕ} (hd : 0 < d) (u b t j : ℕ) (z : Point)
    (h : Rotation ((l + d*b*2^u)*3^j) (d*2^(t+1)) z) :
    ‖circle (angle ((l : ℝ)/d) u b t j) - value R48 z‖ ≤ 32 / (R48 : ℝ) := by
  have hm := h.bound (by positivity)
  have he : angle ((l : ℝ)/d) u b t j =
      2 * π * (((l + d*b*2^u)*3^j : ℕ) : ℝ) / ((d*2^(t+1) : ℕ) : ℝ) := by
    rw [angle]
    push_cast
    field_simp
    <;> ring
  rw [he]
  exact hm

end
end CollatzLocal.Narrow.ArcInteger
end

/-!
# Integer prices and a decidable cell certificate

A raw certificate supplies fixed-point rows and rotations, with upper
prices and debit entries. All rounding is outward. The same dyadic
phase test applies at an individual rational turn and at a cell center.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ArcInteger
open Five.Baby

def Lnum (d : ℕ) : ℕ :=
  localSeed d * 1075 ^ (min d 85 - 16) * 1030 ^ (d - 85)

def Lden (d : ℕ) : ℕ :=
  1000 * 1000 ^ (min d 85 - 16) * 1000 ^ (d - 85)

def Snum (s : ℕ) : ℕ := 5650 * Lden (min 180 (s+4))
def Sden (s : ℕ) : ℕ := Lnum (min 180 (s+4)) * (1000 + gain s)
def Pnum (s j : ℕ) : ℕ := if j < s then Snum (s-j) else 17^(j-s)
def Pden (s j : ℕ) : ℕ := if j < s then Sden (s-j) else 16^(j-s)

def discount (v : ℕ) : ℕ :=
  if v < 40 then 999
  else if v < 133 then (if (v-40) % 3 = 0 then 902 else 0)
  else if v < 151 then (if (v-133) % 9 = 0 then 866 else 0)
  else if (v-151) % 17 = 0 then 756 else 0

theorem Lnum_pos (d : ℕ) : 0 < Lnum d := by
  have hs : 0 < localSeed d := by unfold localSeed; split <;> decide
  unfold Lnum
  positivity

theorem Lden_pos (d : ℕ) : 0 < Lden d := by unfold Lden; positivity

theorem Sden_pos (s : ℕ) : 0 < Sden s :=
  Nat.mul_pos (Lnum_pos _) (by omega)

theorem Pden_pos (s j : ℕ) : 0 < Pden s j := by
  rw [Pden]
  split
  · exact Sden_pos _
  · positivity

theorem discount_eq (v : ℕ) : skipDiscount v = (discount v : ℝ) / 1000 := by
  unfold discount skipDiscount
  split_ifs <;> norm_num

theorem local_eq (d : ℕ) : localWeight d = (Lnum d : ℝ) / Lden d := by
  rw [localWeight, Lnum, Lden, show (1.075 : ℝ) = 1075 / 1000 by norm_num,
    show (1.030 : ℝ) = 1030 / 1000 by norm_num, div_pow, div_pow, div_mul_div_comm,
    div_mul_div_comm]
  push_cast <;> rfl

theorem steep_eq (s : ℕ) : steepBound s = (Snum s : ℝ) / Sden s := by
  rw [steepBound, shortBound, local_eq, Snum, Sden]
  have hn := Lnum_pos (min 180 (s+4))
  have hd := Lden_pos (min 180 (s+4))
  push_cast
  field_simp
  <;> ring

theorem price_eq (s j : ℕ) :
    arcPrice steepBound 1.0625 s j = (Pnum s j : ℝ) / Pden s j := by
  rw [arcPrice, Pnum, Pden]
  split
  · exact steep_eq _
  rw [show (1.0625 : ℝ) = 17/16 by norm_num, div_pow]
  push_cast
  rfl

theorem price_bound {s j K w : ℕ} (hk : 0 < K)
    (h : Pnum s j * K * Sden s ≤ w * Snum s * Pden s j) :
    arcPrice steepBound 1.0625 s j ≤ (w : ℝ) / K * steepBound s := by
  rw [price_eq, steep_eq, div_mul_div_comm, div_le_div_iff₀
    (by exact_mod_cast Pden_pos s j) (by exact_mod_cast Nat.mul_pos hk (Sden_pos s)),
    ← mul_assoc]
  exact_mod_cast h

def Variation (r d t j v : ℕ) : Prop :=
  32 + 2 * R48 ≤ v ∨
    32 * (7*d*2^(t+1)) + 44*r*3^j*R48 ≤ v * (7*d*2^(t+1))

instance (r d t j v : ℕ) : Decidable (Variation r d t j v) := by
  unfold Variation; infer_instance

theorem Variation.bound {r d t j v : ℕ} (hd : 0 < d) (h : Variation r d t j v) :
    variation ((r : ℝ)/d) t j + 32 / (R48 : ℝ) ≤ (v : ℝ) / R48 := by
  have hr := r48_pos
  rw [variation]
  rcases h with h | h
  · refine le_trans (add_le_add (min_le_left _ _) le_rfl) ?_
    have he : 32 + 2 * (R48 : ℝ) ≤ v := by exact_mod_cast h
    field_simp
    linarith only [he]
  refine le_trans (add_le_add (min_le_right _ _) le_rfl) ?_
  have he : 32 * (7*(d : ℝ)*2^(t+1)) + 44*r*3^j*(R48 : ℝ) ≤
      v * (7*(d : ℝ)*2^(t+1)) := by exact_mod_cast h
  field_simp
  linarith only [he]

structure Receipt where
  n : ℕ
  M : ℕ
  K : ℕ
  a : Row
  z : Row
  w : ℕ → ℕ
  v : ℕ → ℕ → ℕ
  q : ℕ → ℕ → ℕ

namespace Receipt

def accept (c : Receipt) (s u b l r d : ℕ) : Bool :=
  decide (0 < c.M ∧ 0 < c.K ∧ 0 < d ∧ c.n ≤ u+17 ∧
    (c.a 0 0).x = c.M ∧ (c.a 0 0).y = 0) &&
  checkTo (fun t => checkTo (fun j => decide (Valid (c.a t j))) (t+1)) (c.n+1) &&
  checkTo (fun t => checkTo (fun j => decide (Rotation ((l+d*b*2^u)*3^j)
    (d*2^(t+1)) (c.z t j) ∧ Variation r d t j (c.v t j))) (t+1)) c.n &&
  checkTo (fun t => checkTo (fun j => decide (Paid R48 (left c.a t j) (right c.a t j)
    (c.z t (j-1)) (c.a (t+1) j) (c.v t (j-1)) (c.q t j))) (t+2)) c.n &&
  checkTo (fun j => decide (Pnum s j * c.K * Sden s ≤ c.w j * Snum s * Pden s j)) (c.n+1) &&
  decide (1000 * debit c.n c.a c.q c.w ≤ discount u * (c.M*c.K))

theorem check_step {n i j : ℕ} {m : ℕ → ℕ} {f : ℕ → ℕ → Bool}
    (h : checkTo (fun t => checkTo (f t) (m t)) n = true)
    (hi : i < n) (hj : j < m i) : f i j = true := by
  have ht := checkTo_sound (f := fun t => checkTo (f t) (m t)) h hi
  exact checkTo_sound ht hj

theorem sound {c : Receipt} {s u b l r d : ℕ} (h : c.accept s u b l r d = true) :
    Tested s u b ((l : ℝ) / d) ((r : ℝ) / d) := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hm,hk,hd,hn,hs⟩,ha⟩,hz⟩,hq⟩,hw⟩,hb⟩
  have hz' (t : ℕ) (ht : t < c.n) (j : ℕ) (hj : j ≤ t) :
      Rotation ((l+d*b*2^u)*3^j) (d*2^(t+1)) (c.z t j) ∧ Variation r d t j (c.v t j) := by
    have he := check_step (m := fun t => t+1) hz ht (Nat.lt_succ_of_le hj)
    exact of_decide_eq_true he
  refine tested (A := c.a) (Z := c.z) (v := c.v) (q := c.q)
    (w := c.w) (err := fun _ _ => 32 / (R48 : ℝ)) hm (by decide : 0 < R48) hk hn hs
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi j hj
    have he := check_step (m := fun t => t+1) ha (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj)
    exact of_decide_eq_true he
  · intro t ht j hj
    exact midpoint hd u b t j _ (hz' t ht j hj).1
  · intro t ht j hj
    exact Variation.bound hd (hz' t ht j hj).2
  · intro t ht j hj
    have he := check_step (m := fun t => t+2) hq ht (Nat.lt_succ_of_le hj)
    exact of_decide_eq_true he
  · intro j hj
    exact price_bound hk (of_decide_eq_true (checkTo_sound hw (Nat.lt_succ_of_le hj)))
  · rw [discount_eq, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000), mul_comm]
    exact_mod_cast hb

end Receipt

end CollatzLocal.Narrow.ArcInteger
end
