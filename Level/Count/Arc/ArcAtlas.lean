module

public import Level.Count.Arc.ArcFast
public import Level.Count.Arc.ArcUpdate

/-!
# Clock cells with transported integer rows

An update need only give the rounded child of the two incoming entries.
A deleted child is charged both incoming magnitudes. A single bound
on scaled midpoint errors is used for the whole trace.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open Five.Baby (Point origin)
open ArcInteger

def xy (p : Point) : Column.Pair ℤ := ⟨p.x,p.y⟩

def activeCharge (b v : ℕ) : ℕ := 3 + (b*v) / (2*R48)

def removedCharge (a b : ℕ) : ℕ := (a+b+1)/2

def charge (keep : Bool) (a b : Point) (v : ℕ) : ℕ :=
  if keep then activeCharge b.b v else removedCharge a.b b.b

def Formed (keep : Bool) (a b z c : Point) : Prop :=
  if keep then xy c = Column.child (xy a) (xy b) (xy z) else c = origin

theorem Formed.paid {keep : Bool} {a b z c : Point} (h : Formed keep a b z c) (v : ℕ) :
    Paid R48 a b z c v (charge keep a b v) := by
  cases keep
  · change c = origin at h
    subst c
    left
    simp only [charge, Bool.false_eq_true, ↓reduceIte, origin, removedCharge]
    omega
  change xy c = Column.child (xy a) (xy b) (xy z) at h
  right
  constructor
  · have he := Column.child_near (xy a) (xy b) (xy z) a.b b.b z.b c.b
    rw [← h] at he
    exact he
  simp only [charge, ↓reduceIte, activeCharge, R48]
  omega

def variationUnits (l t j : ℕ) : ℕ :=
  256 + min (2*R48) (44*3^j*R48 / (7*2^(l+1)*2^(t+1)) + 1)

theorem variation_le (l t j : ℕ) :
    variation (1 / (2:ℝ)^(l+1)) t j + 256 / (R48 : ℝ) ≤
      (variationUnits l t j : ℝ) / R48 := by
  have hv : 44*3^j*R48 ≤
      (7*2^(l+1)*2^(t+1)) * (44*3^j*R48 / (7*2^(l+1)*2^(t+1)) + 1) :=
    (Nat.lt_mul_div_succ _ (by positivity)).le
  have he : (44:ℝ)*3^j*R48 ≤ (7*2^(l+1)*2^(t+1)) *
      (((44*3^j*R48 / (7*2^(l+1)*2^(t+1)) : ℕ) : ℝ)+1) := by exact_mod_cast hv
  have hr := r48_pos
  rw [variation, variationUnits, Nat.cast_add, Nat.cast_ofNat, add_div, add_comm]
  refine add_le_add le_rfl ?_
  rcases le_total (2*R48) (44*3^j*R48 / (7*2^(l+1)*2^(t+1)) + 1) with h|h
  · rw [min_eq_left h,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ hr.ne']
    exact min_le_left _ _
  rw [min_eq_right h,Nat.cast_add,Nat.cast_one]
  refine (min_le_right _ _).trans ?_
  field_simp
  linarith only [he]

def basePrice (s j : ℕ) : ℕ :=
  let den := Snum s * Pden s j
  (Pnum s j * (2^28) * Sden s + den - 1) / den

theorem basePrice_sound (s j : ℕ) :
    Pnum s j * (2^28) * Sden s ≤ basePrice s j * Snum s * Pden s j := by
  have hs : 0 < Snum s := Nat.mul_pos (by decide) (Lden_pos _)
  have hd := Nat.mul_pos hs (Pden_pos s j)
  let x := Pnum s j * (2^28) * Sden s
  let y := Snum s * Pden s j
  have he := Nat.lt_mul_div_succ (x+y-1) hd
  rw [Nat.mul_add,mul_one] at he
  rw [Nat.mul_assoc (basePrice s j), Nat.mul_comm (basePrice s j)]
  change x ≤ y * ((x+y-1)/y)
  change x+y-1 < y*((x+y-1)/y)+y at he
  omega

def ceiling (s j : ℕ) : ℕ → ℕ
  | 0 => basePrice s j
  | n+1 => max (basePrice (s+n+1) j) (ceiling s j n)

theorem basePrice_le {d s n : ℕ} (hl : s ≤ d) (hu : d ≤ s+n) (j : ℕ) :
    basePrice d j ≤ ceiling s j n := by
  induction n with
  | zero => rw [show d = s by omega]; exact le_rfl
  | succ n ih =>
    rw [ceiling]
    rcases eq_or_lt_of_le hu with he | he
    · rw [he, Nat.add_succ]
      exact le_max_left _ _
    exact le_max_of_le_right (ih (by omega))

def weights (s j : ℕ) : ℕ := ceiling s j (176-s)

theorem weights_sound {s d : ℕ} (hl : s ≤ d) (hu : d ≤ 176) (j : ℕ) :
    arcPrice steepBound 1.0625 d j ≤ (weights s j : ℝ) / (2^28 : ℕ) * steepBound d := by
  apply price_bound (by decide)
  refine (basePrice_sound d j).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (basePrice_le hl (by omega : d ≤ s+(176-s)) _))

def pay (l : ℕ) (A : Row) (keep : ℕ → ℕ → Bool) (t j : ℕ) : ℕ :=
  charge (keep t j) (left A t j) (right A t j) (variationUnits l t (j-1))

structure Run (s u l : ℕ) where
  n : ℕ
  A : Row
  Z : Row
  keep : ℕ → ℕ → Bool
  time : n ≤ u + 17
  start : (A 0 0).x = 2^50 ∧ (A 0 0).y = 0
  valid : ∀ t ≤ n, ∀ j ≤ t, Valid (A t j)
  step : ∀ t < n, ∀ j ≤ t+1, Formed (keep t j) (left A t j) (right A t j)
    (Z t (j-1)) (A (t+1) j)
  budget : 1000 * debit n A (pay l A keep) (weights s) ≤ discount u * (2^50 * 2^28)

theorem Run.test {s d u b l : ℕ} (run : Run s u l) (hl : s ≤ d) (hu : d ≤ 176)
    {θ : ℝ}
    (hz : ∀ t < run.n, ∀ j ≤ t,
      ‖circle (angle θ u b t j) - value R48 (run.Z t j)‖ ≤ 256 / (R48 : ℝ)) :
    Tested d u b θ (1 / (2:ℝ)^(l+1)) := by
  refine tested (M := 2^50) (K := 2^28) (A := run.A)
    (R := R48) (Z := run.Z) (err := fun _ _ => 256 / (R48 : ℝ))
    (v := variationUnits l) (q := pay l run.A run.keep) (w := weights s)
    (by decide) (by decide) (by decide) run.time run.start run.valid hz
    (fun t _ j _ => variation_le l t j) (fun t ht j hj => (run.step t ht j hj).paid _)
    (fun j _ => weights_sound hl hu j) ?_
  rw [discount_eq, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 1000), mul_comm]
  exact_mod_cast run.budget

end CollatzLocal.Narrow.Trace
end

/-!
# The two factors of a midpoint rotation

For t below the skip u the lift contributes an integral number of
turns. For the remaining t the signed exponent of 3 addresses one
cyclic dyadic table. Rounding a complex product to the same denominator
uses the child residual with a zero left parent.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open scoped ComplexConjugate Real
open ArcInteger LiftCycle
open Five.Baby (Point origin coord)

noncomputable def centre (i l : ℕ) : ℝ := ((2*i+1 : ℕ) : ℝ) / ((2^(l+1) : ℕ) : ℝ)

def base (i l t j : ℕ) : Point :=
  phasePoint ((2*i+1)*3^j) (2^(l+1)*2^(t+1))

def flip (p : Point) : Point := ⟨p.x,-p.y,p.b⟩

def table (h i : ℕ) : Point := phasePoint (3^i % 2^h) (2^h)

def twist (h : ℕ) (neg : Bool) (r j : ℕ) : Point :=
  let p := table h ((r+j) % period (max 3 h))
  if neg then flip p else p

def product (p q : Point) : Point :=
  Column.asPoint (Column.child ⟨0,0⟩ (xy p) ⟨2*q.x,2*q.y⟩) 0

def rotation (i l u : ℕ) (neg : Bool) (r t j : ℕ) : Point :=
  if t < u then base i l t j
  else product (base i l t j) (twist (t+1-u) neg r j)

theorem base_close (i l u t j : ℕ) :
    ‖circle (angle (centre i l) u 0 t j) - value R48 (base i l t j)‖ ≤
      32 / (R48 : ℝ) := by
  apply ArcInteger.midpoint (l := 2*i+1) (d := 2^(l+1)) (by positivity)
  simp only [mul_zero,zero_mul,add_zero,base]
  exact phasePoint_ok _ _

theorem flip_value (p : Point) : value R48 (flip p) = conj (value R48 p) := by
  simp [value, flip, coord]
  <;> ring

theorem table_close (h i : ℕ) :
    ‖entry h i - value R48 (table h i)‖ ≤ 32 / (R48 : ℝ) := by
  let m := 3^i % 2^h
  have he : entry h i = circle (2 * π * m / ((2^h : ℕ) : ℝ)) := by
    have ht := ZMod.stdAddChar_coe (N := 2^h) (m : ℤ)
    have hm : (m : ZMod (2^h)) = (3:ZMod (2^h))^i := by
      rw [show m = 3^i % 2^h from rfl, ZMod.natCast_mod]
      push_cast
      rfl
    rw [entry,turn,circle]
    push_cast at ht ⊢
    rw [hm] at ht
    rw [ht]
    congr 1
    ring
  rw [he]
  exact (phasePoint_ok _ _).bound (by positivity)

theorem entry_reduce (h i : ℕ) :
    entry h (i % period (max 3 h)) = entry h i := by
  obtain ⟨k,_,he⟩ := period_odd (le_max_left 3 h)
  have hp (m : ℕ) : entry h (m + period (max 3 h)) = entry h m := by
    refine turn_eq ((pow_dvd_pow 2 (le_max_right 3 h)).trans ?_)
    refine ⟨3^m*k, ?_⟩
    rw [pow_add,he]
    ring
  let z := period (max 3 h)
  have ha (m : ℕ) : entry h (i % z + z * m) = entry h (i % z) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]
  rw [← ha (i/z), Nat.mod_add_div]

theorem twist_close {h r b : ℕ} {neg : Bool} (hf : Fits h neg r b) (j : ℕ) :
    ‖turn h ((b : ℤ)*3^j) - value R48 (twist h neg r j)‖ ≤ 32 / (R48 : ℝ) := by
  have he : turn h (signed neg b * 3^j) = entry h (r+j) := by
    apply turn_eq
    rw [pow_add, ← sub_mul]
    exact dvd_mul_of_dvd_left hf _
  have ha := table_close h ((r+j) % period (max 3 h))
  rw [entry_reduce, ← he] at ha
  cases neg
  · exact ha
  simp only [signed, ↓reduceIte, neg_mul, turn, Int.cast_neg, AddChar.map_neg_eq_conj] at ha
  simp only [twist, ↓reduceIte, flip_value]
  have hb := ha
  rw [← Complex.norm_conj, map_sub] at hb
  simpa only [turn, starRingEnd_self_apply] using hb

theorem product_error (p q : Point) :
    ‖value R48 p * value R48 q - value R48 (product p q)‖ ≤ 2 / (R48 : ℝ) := by
  let z : Point := ⟨2*q.x,2*q.y,0⟩
  have h : Near R48 origin p z (product p q) (4*R48) :=
    Column.child_near ⟨0,0⟩ (xy p) (xy z) 0 p.b 0 0
  have hz : value R48 z = 2 * value R48 q := by
    simp only [z,value,coord]
    push_cast
    ring
  have he := h.bound (by decide : 0 < R48) (by decide)
  rw [value_origin, zero_div, zero_add, hz,
    show value R48 p * (2 * value R48 q) / 2 = value R48 p * value R48 q by ring] at he
  exact he.trans (by norm_num [R48])

theorem product_close {p q : Point} {a z : ℂ}
    (ha : ‖a‖ = 1) (hz : ‖z‖ = 1)
    (hp : ‖a - value R48 p‖ ≤ 32 / (R48 : ℝ))
    (hq : ‖z - value R48 q‖ ≤ 32 / (R48 : ℝ)) :
    ‖a*z - value R48 (product p q)‖ ≤ 256 / (R48 : ℝ) := by
  have hb : ‖value R48 p‖ ≤ 2 := by
    refine (norm_le_norm_sub_add _ a).trans ?_
    rw [norm_sub_rev,ha]
    exact (add_le_add hp le_rfl).trans (by norm_num [R48])
  have hr : ‖a*z - value R48 p * value R48 q‖ ≤ 32 / (R48 : ℝ) + 2 * (32 / (R48 : ℝ)) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (value R48 p*z) _).trans ?_
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, hz, mul_one]
    exact add_le_add hp (mul_le_mul hb hq (norm_nonneg _) (by norm_num))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (value R48 p * value R48 q) _).trans ?_
  exact (add_le_add hr (product_error _ _)).trans (by norm_num [R48])

theorem early (θ : ℝ) {t u : ℕ} (htu : t < u) (b j : ℕ) :
    circle (angle θ u b t j) = circle (angle θ u 0 t j) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le htu
  let z : ℤ := (b:ℤ)*2^k*3^j
  have hz : turn 0 z = 1 := by
    have he : turn 0 z = turn 0 0 := turn_eq (by simp)
    rw [he]
    simp [turn]
  rw [← mul_one (circle (angle θ u 0 t j)), ← hz, turn, ZMod.stdAddChar_coe,
    circle, circle, ← Complex.exp_add]
  congr 1
  unfold angle z
  rw [hk, pow_add]
  push_cast
  field_simp
  <;> ring

theorem rotation_close {h b r t u : ℕ} {neg : Bool} (hf : Fits h neg r b)
    (ht : t < u+h) (i l j : ℕ) :
    ‖circle (angle (centre i l) u b t j) - value R48 (rotation i l u neg r t j)‖ ≤
      256 / (R48 : ℝ) := by
  rw [rotation]
  split
  · rw [early _ (by assumption)]
    exact (base_close _ _ _ _ _).trans (by norm_num [R48])
  have he := LiftCycle.split (centre i l) u (t+1-u) b j (by omega)
  rw [show u+(t+1-u)-1 = t by omega] at he
  rw [he]
  refine product_close (Complex.norm_exp_I_mul_ofReal _) ?_ (base_close _ _ _ _ _)
    (twist_close (hf.weaken (by omega)) _)
  rw [turn]
  exact AddChar.norm_apply _ _

end CollatzLocal.Narrow.Trace
end

/-!
# Covering all depth and lift parameters by interval subdivisions

The lower cutoff follows from 3^200 ≤ 2^317 and a leading-zero
certificate for the interval. Each retained trace covers every deeper
depth up to 176 and every extension of its dyadic address.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger LiftCycle CollatzPosDens

def Branch (s i l u h : ℕ) (neg : Bool) (r : ℕ) : Prop :=
  ∀ b, Fits h neg r b → ∀ d, s ≤ d → d ≤ 176 →
    Tested d u b (centre i l) (1 / (2:ℝ)^(l+1))

variable {s i l u h k j d r : ℕ} {neg : Bool}

theorem Branch.ofRun (run : Run s u l) (hn : run.n ≤ u+h)
    (hz : ∀ t < run.n, ∀ j ≤ t, run.Z t j = rotation i l u neg r t j) :
    Branch s i l u h neg r := by
  intro b hf d hl hu
  apply run.test hl hu
  intro t ht j hj
  rw [hz t ht j hj]
  exact rotation_close hf (ht.trans_le hn) _ _ _

theorem Branch.split (hh : 3 ≤ h)
    (ha : Branch s i l u (h+1) neg r)
    (hb : Branch s i l u (h+1) neg (r + period h)) :
    Branch s i l u h neg r := by
  intro b hf
  rcases hf.children hh with h₁|h₂
  · exact ha b h₁
  exact hb b h₂

def width (l : ℕ) : ℕ := 2^(13-l)

theorem width_eq (hl : l ≤ 13) : 2^l * width l = 8192 := by
  rw [width, ← pow_add, Nat.add_sub_of_le hl]
  decide

theorem width_step (hl : l < 13) : width l = 2 * width (l+1) := by
  rw [width,width,show 13-l = 13-(l+1)+1 by omega, pow_succ']

def depth (u j : ℕ) : ℕ := max 11 ((200*(u+j)+316)/317)

theorem depth_le (hl : l ≤ 13) (hj : (i+1)*2^j ≤ 2^l)
    (hk : k+1 ≤ (i+1)*width l) (hd : 11 ≤ d) (he : 2^(u+13) ≤ (k+1)*3^d) :
    depth u j ≤ d := by
  have hq : (k+1)*2^j ≤ 2^13 := by
    refine (Nat.mul_le_mul_right (2^j) hk).trans ?_
    rw [Nat.mul_right_comm, show (2:ℕ)^13 = 8192 by decide]
    exact (Nat.mul_le_mul_right _ hj).trans_eq (width_eq hl)
  have hr : (2:ℕ)^(u+j) ≤ 3^d := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < (2:ℕ)^13)
    rw [← pow_add, Nat.add_right_comm, pow_add]
    refine (Nat.mul_le_mul_right _ he).trans ?_
    rw [Nat.mul_right_comm, Nat.mul_comm (3^d)]
    exact Nat.mul_le_mul_right _ hq
  have hs : 200 * (u+j) ≤ 317*d := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
    rw [Nat.mul_comm 200, pow_mul, pow_mul]
    refine (Nat.pow_le_pow_left hr 200).trans ?_
    rw [← pow_mul, Nat.mul_comm d, pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  unfold depth
  omega

theorem bounds (hl : l ≤ 13) (ha : i*width l ≤ k) (hb : k+1 ≤ (i+1)*width l) :
    centre i l - 1 / (2:ℝ)^(l+1) ≤ k / (8192 : ℝ) ∧
      ((k:ℝ)+1) / 8192 ≤ centre i l + 1 / (2:ℝ)^(l+1) := by
  have hw : Window k 8192 (2*i+1) 1 (2^(l+1)) := by
    have h₁ := Nat.mul_le_mul_right (2^l) ha
    have h₂ := Nat.mul_le_mul_right (2^l) hb
    rw [Nat.mul_assoc, Nat.mul_comm (width l), width_eq hl] at h₁
    rw [Nat.mul_assoc (i+1), Nat.mul_comm (width l), width_eq hl] at h₂
    refine ⟨by positivity, ?_, ?_⟩
    · rw [pow_succ, Nat.add_mul, ← Nat.mul_assoc k]
      refine Nat.add_le_add_right ?_ _
      rw [Nat.mul_assoc 2, Nat.mul_comm 2]
      exact Nat.mul_le_mul_right 2 h₁
    rw [pow_succ, ← Nat.mul_assoc (k+1), show 2*i+1+1 = (i+1)*2 by omega,
      Nat.mul_right_comm (i+1) 2]
    exact Nat.mul_le_mul_right 2 h₂
  simpa only [centre, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hw.bounds (by decide)

def Tile (i l u : ℕ) : Prop :=
  ∀ k, i*width l ≤ k → k+1 ≤ (i+1)*width l → ∀ b, Odd b →
    ∀ d, 11 ≤ d → d ≤ 176 → 2^(u+13) ≤ (k+1)*3^d →
      ∃ c r : ℝ, c-r ≤ k / (8192 : ℝ) ∧ ((k:ℝ)+1) / 8192 ≤ c+r ∧ Tested d u b c r

theorem Tile.done (hl : l ≤ 13) (hj : (i+1)*2^j ≤ 2^l)
    (ht : depth u j ≤ 176 → ∀ neg : Bool, ∀ r < period 3, Branch (depth u j) i l u 3 neg r) :
    Tile i l u := by
  intro k ha hb b ho d hd hu he
  have hs := depth_le hl hj hb hd he
  obtain ⟨sign,p,hp,hf⟩ := first ho
  have hx := bounds hl ha hb
  exact ⟨_,_,hx.1,hx.2,ht (hs.trans hu) sign p hp b hf d hs hu⟩

theorem Tile.split (hl : l < 13) (ha : Tile (2*i) (l+1) u) (hb : Tile (2*i+1) (l+1) u) :
    Tile i l u := by
  intro k h₁ h₂
  rw [width_step hl, ← Nat.mul_assoc, Nat.mul_comm i 2] at h₁
  rw [width_step hl, ← Nat.mul_assoc, Nat.mul_comm (i+1) 2, Nat.mul_add, Nat.mul_one] at h₂
  by_cases hk : k+1 ≤ (2*i+1)*width (l+1)
  · exact ha _ h₁ hk
  exact hb _ (by omega) h₂

def Sweep : Prop := ∀ u ≤ 277, 0 < discount u → Tile 0 1 u

theorem Sweep.cover (h₀ : LowCover 3) (h₁ : Sweep) : ArcCover := by
  have h₀ := first_low h₀
  constructor
  · intro s hs ht u hu hp a ha ho he hx
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, a = (k : ℤ) := ⟨a.toNat, (Int.toNat_of_nonneg ha.le).symm⟩
    have hk : 0 < k := by exact_mod_cast ha
    have ho' : Odd k := by exact_mod_cast ho
    have he' : 2^(u+1)*k ≤ 3^s := by exact_mod_cast he
    have ht' : k < 3^s := by
      rw [pow_succ', mul_assoc] at he'
      have hp2 : 0 < (2 : ℕ)^u := by positivity
      have h : k ≤ 2^u*k := le_mul_of_one_le_left hk.le hp2
      omega
    have hx' : ¬3 ∣ k := by
      rw [Int.cast_natCast] at hx
      have hu' := (isResidueUnit_iff_isUnit hs _).mpr hx
      rwa [IsResidueUnit, ZMod.val_natCast_of_lt ht'] at hu'
    obtain ⟨b,hb,hd,c,hc⟩ := h₀ s hs ht u hu (discount_pos hp) k hk ho' he' hx'
    refine ⟨b,hb,by exact_mod_cast hd,?_⟩
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,
      Int.cast_natCast,zero_div] using Receipt.sound hc
  intro u hu hp i hi b _ ho s hs ht he
  have hw : width 1 = 4096 := by decide
  apply h₁ u hu (discount_pos hp) i (by simp) _ b ho s hs ht he
  rw [hw]
  omega

end CollatzLocal.Narrow.Trace
end
