module

public import Level.Count.Arc.ArcInteger
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Parallel products of bounded integers

Write each input in radix B = 2^w. A spaced copy of the second input
turns ordinary multiplication into an outer product. The mask retains
the diagonal. Reduction modulo B^(n+1)-1 then returns the n products
to consecutive positions.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Diagonal
open Finset

def vec (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, b^i * f i
def atDigit (b x i : ℕ) : ℕ := x / b^i % b
def copies (b n : ℕ) : ℕ := (b^n-1)/(b-1)
def Radix (b n : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < n, f i < b

variable {b w x n d i : ℕ} {f g : ℕ → ℕ}

theorem vec_congr (h : ∀ i < n, f i = g i) : vec b n f = vec b n g :=
  sum_congr rfl fun i hi => congrArg (b^i * ·) (h i (mem_range.mp hi))

theorem vec_head (b n : ℕ) (f : ℕ → ℕ) :
    vec b (n+1) f = f 0 + b * vec b n (fun i => f (i+1)) := by
  rw [vec, vec, sum_range_succ', mul_sum, pow_zero, one_mul, add_comm]
  refine congrArg (f 0 + ·) (sum_congr rfl fun i _ => ?_)
  rw [pow_succ', mul_assoc]

theorem vec_tail (b n : ℕ) (f : ℕ → ℕ) :
    vec b (n+1) f = vec b n f + b^n * f n := sum_range_succ _ _

theorem Radix.tail (h : Radix b (n+1) f) : Radix b n (fun i => f (i+1)) :=
  fun i hi => h (i+1) (Nat.succ_lt_succ hi)

theorem Radix.lt (h : Radix b n f) : vec b n f < b^n := by
  induction n generalizing f with
  | zero => simp [vec]
  | succ n ih =>
    have h₀ := h 0 (by omega)
    have he := Nat.mul_le_mul_left b (ih h.tail)
    change b * (_ + 1) ≤ _ at he
    rw [Nat.mul_add, mul_one] at he
    rw [vec_head, pow_succ']
    omega

theorem Radix.get (h : Radix b n f) (hi : i < n) :
    atDigit b (vec b n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have h₀ := h 0 (by omega)
    rw [vec_head]
    cases i with
    | zero =>
      rw [atDigit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀]
    | succ i =>
      rw [atDigit, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt h₀, zero_add]
      exact ih h.tail (by omega : i < n)

theorem recover (hb : 0 < b) (h : x < b^n) : vec b n (atDigit b x) = x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at h
    simp [vec, show x = 0 by omega]
  | succ n ih =>
    have ht : x/b < b^n := by
      rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]
      exact h
    have he : (fun i => atDigit b x (i+1)) = atDigit b (x/b) := by
      funext i
      rw [atDigit, atDigit, Nat.div_div_eq_div_mul, pow_succ']
    rw [vec_head, he, ih ht, atDigit, pow_zero, Nat.div_one, Nat.mod_add_div]

theorem scale (b n c : ℕ) (f : ℕ → ℕ) : c * vec b n f = vec b n (fun i => c * f i) := by
  rw [vec, vec, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem copies_eq (hb : 1 < b) (n c : ℕ) : c * copies b n = vec b n (fun _ => c) := by
  have h (n : ℕ) : (b-1) * vec b n (fun _ => 1) + 1 = b^n := by
    induction n with
    | zero => simp [vec]
    | succ n ih =>
      rw [vec_tail, mul_one, mul_add, pow_succ']
      have he := congrArg (· * b^n) (show b-1+1 = b by omega)
      rw [add_mul, one_mul] at he
      omega
  rw [copies, ← h n, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < b-1),
    scale]
  simp only [mul_one]

private theorem and_remainder (x w : ℕ) :
    x &&& (2^w-1) = x % 2^w := by
  have hb : 0 < (2:ℕ)^w := by positivity
  have ha : x &&& (2^w-1) < 2^w := (Nat.and_le_right ..).trans_lt (by omega)
  rw [← Nat.mod_eq_of_lt ha, Nat.and_mod_two_pow, Nat.mod_eq_of_lt
    (by omega : 2^w-1 < 2^w), Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.mod_lt _ hb)]

private theorem and_digit {a : ℕ} (h : b = 2^a) (x y i : ℕ) :
    atDigit b (x &&& y) i = atDigit b x i &&& atDigit b y i := by
  rw [atDigit, atDigit, atDigit, h, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

private theorem rem_digit (x : ℕ) (hi : i < d) :
    atDigit b (x % b^d) i = atDigit b x i := by
  rw [atDigit, atDigit, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
    ← pow_succ, Nat.mod_mod_of_dvd x (pow_dvd_pow b hi)]

private theorem square_digit (hb : 0 < b) (x : ℕ) (hi : i < d) :
    atDigit (b^(d+1)) x i % b = atDigit b (atDigit (b^d) x i) i := by
  change (x / (b^(d+1))^i % b^(d+1)) % b = atDigit b (x / (b^d)^i % b^d) i
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (Nat.succ_ne_zero d)),
    rem_digit _ hi, atDigit, Nat.div_div_eq_div_mul, pow_succ, mul_pow]

def extract (w n d x y : ℕ) : ℕ :=
  x * y &&& ((2^w-1) * copies ((2^w)^(d+1)) n)

theorem extract_eq (hw : 0 < w) (hd : n ≤ d)
    (h : ∀ i < n, ∀ j < n, f i * g j < 2^w) :
    extract w n d (vec (2^w) n f) (vec ((2^w)^d) n g) =
      vec ((2^w)^(d+1)) n (fun i => f i * g i) := by
  let b := 2^w
  let X := vec b n f
  let Y := vec (b^d) n g
  let mask := (b-1) * copies (b^(d+1)) n
  have hb : 1 < b := Nat.one_lt_pow hw.ne' (by decide)
  have hb' := (zero_lt_one.trans hb)
  have hB : 1 < b^(d+1) := Nat.one_lt_pow (Nat.succ_ne_zero _) hb
  have hn : b-1 < b^(d+1) :=
    lt_of_lt_of_le (by omega : b-1 < b) (Nat.le_self_pow (by omega) b)
  have hm : mask = vec (b^(d+1)) n (fun _ => b-1) := copies_eq hB _ _
  have hm' : Radix (b^(d+1)) n (fun _ => b-1) := fun _ _ => hn
  have hxy : X*Y = vec (b^d) n (fun i => g i * X) := by
    unfold Y
    rw [scale]
    exact vec_congr fun _ _ => Nat.mul_comm _ _
  have hc (j : ℕ) (hj : j < n) : Radix b n (fun i => g j * f i) :=
    fun i hi => (mul_comm ..).trans_lt (h i hi j hj)
  have hf : Radix (b^d) n (fun i => g i * X) := by
    intro j hj
    change g j * vec b n f < b^d
    rw [scale]
    exact (hc j hj).lt.trans_le (Nat.pow_le_pow_right hb' hd)
  change X*Y &&& mask = vec (b^(d+1)) n _
  have hl : X*Y &&& mask < (b^(d+1))^n :=
    (Nat.and_le_right ..).trans_lt (hm.trans_lt hm'.lt)
  rw [← recover (by positivity : 0 < b^(d+1)) hl]
  refine vec_congr fun i hi => ?_
  rw [and_digit (show b^(d+1) = 2^(w*(d+1)) by rw [pow_mul]),
    hm, hm'.get hi, and_remainder, square_digit hb' _ (hi.trans_le hd), hxy, hf.get hi]
  change atDigit b (g i * vec b n f) i = f i * g i
  rw [scale, (hc i hi).get hi, mul_comm]

private theorem wrap (hb : 1 < b) (hf : Radix b n f) :
    vec (b^(n+2)) n f % (b^(n+1)-1) = vec b n f := by
  let D := b^(n+1)-1
  have hp : 0 < b^n := by positivity
  have hB : b^n < b^(n+1) := Nat.pow_lt_pow_right hb (by omega)
  have hd : b^(n+1) ≡ 1 [MOD D] := by
    change b^(n+1) % D = 1 % D
    rw [show b^(n+1) = D+1 by unfold D; omega, Nat.add_mod_left]
  have he : b^(n+2) ≡ b [MOD D] := by
    rw [pow_succ]
    simpa only [one_mul] using hd.mul_right b
  have hc (k : ℕ) : vec (b^(n+2)) k f ≡ vec b k f [MOD D] := by
    induction k with
    | zero => simp [vec, Nat.ModEq]
    | succ k ih =>
      rw [vec_tail, vec_tail]
      exact ih.add ((he.pow k).mul_right _)
  exact (show vec (b^(n+2)) n f % D = vec b n f % D from hc n).trans
    (Nat.mod_eq_of_lt (hf.lt.trans_le (show b^n ≤ D by unfold D; omega)))

def spread (w n x : ℕ) : ℕ := extract w n n x (copies ((2^w)^n) n)

theorem spread_eq (hw : 0 < w) (hn : 0 < n) (hf : Radix (2^w) n f) :
    spread w n (vec (2^w) n f) = vec ((2^w)^(n+1)) n f := by
  have hb : 1 < (2 : ℕ)^w := Nat.one_lt_pow hw.ne' (by decide)
  have he := copies_eq (Nat.one_lt_pow hn.ne' hb) n 1
  rw [one_mul] at he
  rw [spread, he, extract_eq hw le_rfl (fun i hi _ _ => by simpa using hf i hi)]
  simp only [mul_one]

def times (w n x y : ℕ) : ℕ :=
  extract w n (n+1) x (spread w n y) % ((2^w)^(n+1)-1)

theorem times_eq (hw : 0 < w) (hn : 0 < n) (hg : Radix (2^w) n g)
    (h : ∀ i < n, ∀ j < n, f i * g j < 2^w) :
    times w n (vec (2^w) n f) (vec (2^w) n g) =
      vec (2^w) n (fun i => f i * g i) := by
  rw [times, spread_eq hw hn hg, extract_eq hw (Nat.le_succ _) h]
  exact wrap (Nat.one_lt_pow hw.ne' (by decide)) (fun i hi => h i hi i hi)

/-! ## Rounded shifts and comparisons on the whole array -/

theorem add_vec (b n : ℕ) (f g : ℕ → ℕ) :
    vec b n f + vec b n g = vec b n (fun i => f i + g i) := by
  simp only [vec, mul_add, sum_add_distrib]

theorem sub_vec (h : ∀ i < n, g i ≤ f i) :
    vec b n f - vec b n g = vec b n (fun i => f i - g i) := by
  have he : vec b n (fun i => f i - g i) + vec b n g = vec b n f := by
    rw [add_vec]
    exact vec_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem mask_vec (hf : Radix (2^w) n f) (hg : Radix (2^w) n g) :
    vec (2^w) n f &&& vec (2^w) n g = vec (2^w) n (fun i => f i &&& g i) := by
  have hl : vec (2^w) n f &&& vec (2^w) n g < (2^w)^n :=
    (Nat.and_le_left ..).trans_lt hf.lt
  rw [← recover (by positivity : 0 < (2 : ℕ)^w) hl]
  refine vec_congr fun i hi => ?_
  rw [and_digit (show 2^w = (2:ℕ)^w by rfl), hf.get hi, hg.get hi]

def drop (w n k x : ℕ) : ℕ :=
  (x >>> k) &&& ((2^(w-k)-1) * copies (2^w) n)

theorem drop_eq {k : ℕ} (hw : 0 < w) (hk : k ≤ w) (hf : Radix (2^w) n f) :
    drop w n k (vec (2^w) n f) = vec (2^w) n (fun i => f i / 2^k) := by
  have hb : 1 < (2:ℕ)^w := Nat.one_lt_pow hw.ne' (by decide)
  have hsmall : 2^(w-k)-1 < (2:ℕ)^w := by
    have h := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (Nat.sub_le w k)
    omega
  let X := vec (2^w) n f >>> k
  let Y := (2^(w-k)-1) * copies (2^w) n
  have he : Y = vec (2^w) n (fun _ => 2^(w-k)-1) := copies_eq hb n _
  have hy : Radix (2^w) n (fun _ => 2^(w-k)-1) := fun _ _ => hsmall
  have hl : X &&& Y < (2^w)^n := (Nat.and_le_right ..).trans_lt (he.trans_lt hy.lt)
  unfold drop
  rw [← recover (by positivity : 0 < (2:ℕ)^w) hl]
  refine vec_congr fun i hi => ?_
  change atDigit (2^w) (X &&& Y) i = f i / 2^k
  rw [and_digit rfl, he, hy.get hi, and_remainder, ← hf.get hi]
  unfold X
  rw [Nat.shiftRight_eq_div_pow, atDigit, atDigit,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.sub_le w k)), Nat.div_div_eq_div_mul,
    Nat.mul_comm (2^k), ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self,
    ← pow_add, Nat.add_sub_of_le hk]

def maximum (w n x y : ℕ) : ℕ :=
  let h := 2^(w-1)
  let mask := h * copies (2^w) n
  let t := ((mask + x - y) &&& mask) / h
  y + (x &&& ((h-1)*t)) - (y &&& ((h-1)*t))

private theorem comparison {x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (2^w + x - y) &&& 2^w = 2^w * (if y ≤ x then 1 else 0) := by
  let a := 2^w + x - y
  have hp : (0 : ℕ) < 2^w := by positivity
  have ha : (a &&& 2^w) / 2^w = a / 2^w &&& 2^w / 2^w := by rw [Nat.and_div_two_pow]
  have hb : (a &&& 2^w) % 2^w = a % 2^w &&& 2^w % 2^w := by rw [Nat.and_mod_two_pow]
  have ht := Nat.mod_add_div (a &&& 2^w) (2^w)
  rw [ha, hb, Nat.div_self hp, Nat.mod_self, Nat.and_zero, Nat.and_one_is_mod, zero_add] at ht
  change a &&& 2^w = _
  rw [← ht]
  by_cases h : y ≤ x
  · have hv : a / 2^w = 1 := by
      apply Nat.div_eq_of_lt_le
      · unfold a; omega
      · unfold a; omega
    simp [h,hv]
  have hv : a / 2^w = 0 := Nat.div_eq_of_lt (by unfold a; omega)
  simp [h,hv]

theorem maximum_eq (hf : Radix (2^w) n f) (hg : Radix (2^w) n g) :
    maximum (w+1) n (vec (2^(w+1)) n f) (vec (2^(w+1)) n g) =
      vec (2^(w+1)) n (fun i => max (f i) (g i)) := by
  let B := 2^(w+1)
  let H := 2^w
  have hB : 1 < B := Nat.one_lt_pow (by omega) (by decide)
  have hH : 0 < H := by unfold H; positivity
  have he : B = H * 2 := pow_succ _ _
  let m (i : ℕ) := if g i ≤ f i then 1 else 0
  have hY : Radix B n g := fun i hi => (hg i hi).trans (by change H < B; omega)
  have hX : Radix B n f := fun i hi => (hf i hi).trans (by change H < B; omega)
  have hmask : Radix B n (fun _ => H) := fun _ _ => (by change H < B; omega)
  have hv : Radix B n (fun i => H + f i - g i) := by
    intro i hi
    have h : f i < H := hf i hi
    change H + f i - g i < B
    omega
  have hm : Radix B n (fun i => (H-1) * m i) := by
    intro i _
    change (H-1) * m i < B
    unfold m
    split <;> simp <;> omega
  have hsel (v : ℕ → ℕ) (hv : Radix H n v) (i : ℕ) (hi : i < n) :
      v i &&& ((H-1) * m i) = if g i ≤ f i then v i else 0 := by
    unfold m
    split
    · rw [mul_one]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (hv i hi)
    · simp
  have ht : ((H * copies B n + vec B n f - vec B n g) &&& (H * copies B n)) / H =
      vec B n m := by
    rw [copies_eq hB, add_vec, sub_vec (fun i hi =>
      (hg i hi).le.trans (Nat.le_add_right H (f i))), mask_vec hv hmask]
    have hh : vec B n (fun i => (H + f i - g i) &&& H) = H * vec B n m := by
      rw [scale]
      exact vec_congr fun i hi => comparison (hf i hi) (hg i hi)
    rw [hh,Nat.mul_div_cancel_left _ hH]
  simp only [maximum, Nat.add_sub_cancel]
  rw [ht,scale,mask_vec hX hm, mask_vec hY hm,add_vec,
    sub_vec (fun i _ => (Nat.and_le_left ..).trans (Nat.le_add_right _ _))]
  refine vec_congr fun i hi => ?_
  rw [hsel f hf i hi, hsel g hg i hi]
  split <;> omega

end CollatzLocal.Narrow.Diagonal
end

/-!
# One cyclic table per dyadic suffix length

At three or more bits each odd lift is a signed power of three. Its
successive turns therefore read consecutive entries from one cycle.
A node in the lift tree has two children, one preserving the starting
index and the other adding one old period.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftCycle
open scoped ComplexConjugate Real

def period (h : ℕ) : ℕ := 2^(h-2)
def signed (neg : Bool) (b : ℕ) : ℤ := if neg then -(b : ℤ) else b
def Fits (h : ℕ) (neg : Bool) (r b : ℕ) : Prop :=
  (2 : ℤ)^h ∣ signed neg b - 3^r

variable {h r b j : ℕ} {neg : Bool}

theorem period_succ (hh : 3 ≤ h) : period (h+1) = 2 * period h := by
  rw [period, period, show h+1-2 = h-2+1 by omega, pow_succ']

theorem period_odd (hh : 3 ≤ h) :
    ∃ k : ℤ, Odd k ∧ (3 : ℤ)^(period h) = 1 + 2^h*k := by
  induction h, hh using Nat.le_induction with
  | base => exact ⟨1, by decide, by norm_num [period]⟩
  | succ h hh ih =>
    obtain ⟨k,hk,he⟩ := ih
    refine ⟨k + 2^(h-1)*k^2, ?_, ?_⟩
    · have hev : Even ((2:ℤ)^(h-1)) := by
        rw [show h-1 = h-2+1 by omega, pow_succ']
        exact even_two_mul _
      exact hk.add_even (hev.mul_right _)
    rw [period_succ hh, Nat.mul_comm 2, pow_mul, he, pow_succ (2:ℤ) h]
    have hr : (2:ℤ)^h = 2^(h-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hr]
    ring

theorem first (hb : Odd b) : ∃ neg : Bool, ∃ r < period 3, Fits 3 neg r b := by
  obtain ⟨k,hk⟩ := hb
  have h : b%8 = 1 ∨ b%8 = 3 ∨ b%8 = 5 ∨ b%8 = 7 := by omega
  rcases h with h | h | h | h
  · exact ⟨false,0, by decide, by norm_num [Fits, signed]; omega⟩
  · exact ⟨false,1, by decide, by norm_num [Fits, signed]; omega⟩
  · exact ⟨true,1, by decide, by norm_num [Fits, signed]; omega⟩
  · exact ⟨true,0, by decide, by norm_num [Fits, signed]; omega⟩

theorem Fits.children (hfit : Fits h neg r b) (hh : 3 ≤ h) :
    Fits (h+1) neg r b ∨ Fits (h+1) neg (r + period h) b := by
  obtain ⟨m,hm⟩ := hfit
  rcases Int.even_or_odd m with he | ho
  · obtain ⟨p,hp⟩ := he
    left
    refine ⟨p, ?_⟩
    rw [hm,hp,pow_succ]
    ring
  obtain ⟨k,hk,he⟩ := period_odd hh
  have hp : Even (m - 3^r*k) := ho.sub_odd (((by decide : Odd (3:ℤ)).pow).mul hk)
  obtain ⟨p,hp⟩ := hp
  right
  refine ⟨p, ?_⟩
  rw [pow_add, he, pow_succ]
  linear_combination hm + (2:ℤ)^h * hp

theorem address (hh : 3 ≤ h) (hb : Odd b) :
    ∃ neg : Bool, ∃ r < period h, Fits h neg r b := by
  induction h, hh using Nat.le_induction with
  | base => exact first hb
  | succ h hh ih =>
    obtain ⟨sign,r,hr,hfit⟩ := ih
    rw [period_succ hh]
    rcases hfit.children hh with ha | ha
    · exact ⟨sign,r,by omega,ha⟩
    · exact ⟨sign,r + period h,by omega,ha⟩

/-- A tested node covers every deeper lift with the same prefix. -/
theorem Fits.weaken (hfit : Fits h neg r b) {k : ℕ} (hk : k ≤ h) : Fits k neg r b :=
  dvd_trans (pow_dvd_pow _ hk) hfit

noncomputable section

def turn (h : ℕ) (x : ℤ) : ℂ := ZMod.stdAddChar (x : ZMod (2^h))
def entry (h i : ℕ) : ℂ := turn h (3^i)
def read (h : ℕ) (neg : Bool) (r j : ℕ) : ℂ :=
  if neg then conj (entry h ((r+j) % period h)) else entry h ((r+j) % period h)

theorem turn_eq {x y : ℤ} (hxy : (2:ℤ)^h ∣ x-y) : turn h x = turn h y := by
  have he : ((x-y : ℤ) : ZMod (2^h)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by exact_mod_cast hxy)
  rw [Int.cast_sub, sub_eq_zero] at he
  rw [turn, turn, he]

theorem entry_period (hh : 3 ≤ h) (i : ℕ) : entry h (i + period h) = entry h i := by
  obtain ⟨k,_,he⟩ := period_odd hh
  refine turn_eq ⟨3^i*k,?_⟩
  rw [pow_add, he]
  ring

theorem entry_mod (hh : 3 ≤ h) (i : ℕ) : entry h (i % period h) = entry h i := by
  have he (m : ℕ) : entry h (i % period h + period h * m) = entry h (i % period h) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, entry_period hh, ih]
  rw [← he (i/period h), Nat.mod_add_div]

theorem Fits.read_eq (hfit : Fits h neg r b) (hh : 3 ≤ h) (j : ℕ) :
    turn h ((b : ℤ)*3^j) = read h neg r j := by
  have he : turn h (signed neg b * 3^j) = entry h (r+j) := by
    apply turn_eq
    rw [pow_add, ← sub_mul]
    exact dvd_mul_of_dvd_left hfit _
  rw [read, entry_mod hh]
  cases neg
  · exact he
  · rw [signed, ite_eq_left rfl, neg_mul, turn, Int.cast_neg, AddChar.map_neg_eq_conj] at he
    rw [← he]
    simp [turn]

theorem split (θ : ℝ) (u h b j : ℕ) (hh : 0 < h) :
    circle (angle θ u b (u+h-1) j) =
      circle (angle θ u 0 (u+h-1) j) * turn h ((b : ℤ)*3^j) := by
  rw [turn, ZMod.stdAddChar_coe, circle, circle, ← Complex.exp_add]
  congr 1
  unfold angle
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u+h), pow_add]
  push_cast
  field_simp
  <;> ring

theorem Fits.factor (hfit : Fits h neg r b) (hh : 3 ≤ h) (θ : ℝ) (u j : ℕ) :
    circle (angle θ u b (u+h-1) j) =
      circle (angle θ u 0 (u+h-1) j) * read h neg r j := by
  rw [split θ u h b j (by omega), hfit.read_eq hh]

end

end CollatzLocal.Narrow.LiftCycle
end

/-!
# Radial upper bounds for simultaneous integer updates

For local errors a linear octagon bound suffices. At a final row four
Pythagorean rotations leave a slope of at most 80/1599. Round up the
tangent estimate using an integer multiplier and one binary shift.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Radial

def dist (x y : ℕ) : ℕ := max x y - min x y

def rotate (a b : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (a*p.1 + b*p.2, dist (a*p.2) (b*p.1))

def square (p : ℕ × ℕ) : ℕ := p.1^2 + p.2^2

def steps (p : ℕ × ℕ) : ℕ × ℕ :=
  rotate 1599 80 (rotate 399 40 (rotate 99 20 (rotate 12 5 p)))

def quick (x y : ℕ) : ℕ := x + ((107*y) >>> 8) + 1
def close (x y : ℕ) : ℕ :=
  let v := steps (x,y)
  ((218973123 * (1599*v.1 + 40*v.2)) >>> 68) + 1

theorem dist_square (x y : ℕ) : dist x y ^ 2 + 2*x*y = x^2+y^2 := by
  rw [dist]
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h]
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring
  rw [max_eq_left h, min_eq_right h]
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

theorem rotate_square (a b : ℕ) (p : ℕ × ℕ) :
    square (rotate a b p) = (a^2+b^2) * square p := by
  apply Nat.add_right_cancel (m := 2*(a*p.2)*(b*p.1))
  simp only [rotate, square, add_assoc, dist_square]
  ring

theorem steps_square (p : ℕ × ℕ) : square (steps p) = 842947313^2 * square p := by
  rw [steps, rotate_square, rotate_square, rotate_square, rotate_square]
  ring

theorem steps_slope (p : ℕ × ℕ) (hp : p.2 ≤ p.1) :
    1599*(steps p).2 ≤ 80*(steps p).1 := by
  have h₀ : 12*(rotate 12 5 p).2 ≤ 5*(rotate 12 5 p).1 := by
    simp only [rotate,dist]
    omega
  have h₁ (q : ℕ × ℕ) (h : 12*q.2 ≤ 5*q.1) :
      99*(rotate 99 20 q).2 ≤ 20*(rotate 99 20 q).1 := by
    simp only [rotate,dist]
    omega
  have h₂ (q : ℕ × ℕ) (h : 99*q.2 ≤ 20*q.1) :
      399*(rotate 399 40 q).2 ≤ 40*(rotate 399 40 q).1 := by
    simp only [rotate,dist]
    omega
  have h₃ (q : ℕ × ℕ) (h : 399*q.2 ≤ 40*q.1) :
      1599*(rotate 1599 80 q).2 ≤ 80*(rotate 1599 80 q).1 := by
    simp only [rotate,dist]
    omega
  exact h₃ _ (h₂ _ (h₁ _ h₀))

theorem quick_bound (x y : ℕ) (h : y ≤ x) : x^2+y^2 ≤ quick x y ^ 2 := by
  have he : 256*x + 107*y ≤ 256 * quick x y := by
    rw [quick, Nat.shiftRight_eq_div_pow]
    omega
  have hs := Nat.pow_le_pow_left he 2
  nlinarith only [hs, Nat.mul_le_mul_right y h, Nat.zero_le (x*y)]

theorem close_bound (x y : ℕ) (h : y ≤ x) : x^2+y^2 ≤ close x y ^ 2 := by
  let v := steps (x,y)
  have he : 1599*v.2 ≤ 80*v.1 := steps_slope _ h
  have hv : 1599^2 * square v ≤ (1599*v.1 + 40*v.2)^2 := by
    rw [square]
    nlinarith only [Nat.mul_le_mul_right v.2 he]
  have ht : 1599*v.1 + 40*v.2 ≤ 1347872753487 * close x y := by
    rw [close, Nat.shiftRight_eq_div_pow]
    change 1599*v.1 + 40*v.2 ≤ 1347872753487 *
      (218973123 * (1599*v.1 + 40*v.2) / 2^68 + 1)
    omega
  have hl := hv.trans (Nat.pow_le_pow_left ht 2)
  unfold v at hl
  rw [steps_square, ← Nat.mul_assoc, mul_pow 1347872753487] at hl
  exact Nat.le_of_mul_le_mul_left hl (by decide)

def Upper (f : ℕ → ℕ → ℕ) : Prop := ∀ x y : ℕ, y ≤ x → x^2 + y^2 ≤ f x y ^ 2

theorem Upper.inside {f : ℕ → ℕ → ℕ} (hf : Upper f) (x y : ℤ) :
    Five.Baby.Inside x y (f (max x.natAbs y.natAbs) (min x.natAbs y.natAbs)) := by
  have he := hf (max x.natAbs y.natAbs) (min x.natAbs y.natAbs)
    min_le_max
  have ht : x.natAbs^2 + y.natAbs^2 ≤
      f (max x.natAbs y.natAbs) (min x.natAbs y.natAbs) ^ 2 := by
    rcases le_total x.natAbs y.natAbs with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm] at he
      rwa [max_eq_right h, min_eq_left h]
    rwa [max_eq_left h, min_eq_right h] at he ⊢
  have hu := (Int.ofNat_le.mpr ht)
  rw [Five.Baby.Inside, ← sq, ← sq, ← sq]
  push_cast at hu
  simpa only [Int.natCast_natAbs, sq_abs] using hu

end CollatzLocal.Narrow.Radial
end
