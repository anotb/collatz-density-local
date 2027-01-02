module
public import D37OriginReset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Source Source.Contact
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def exponent : ℝ := 463/500
def deficit : ℝ := 37/500
def speed : ℝ := 12623/1600000
def wave (m : ℕ) := e (-(speed*m))
def band (j : ℕ) := (3:ℕ)^23*3^j
def roofAt (T : ℕ) := (2:ℕ)^(T+41)

structure Law {k : Kernel} (p : k.Rule) : Prop where
  plain : k.credit=false
  rate : k.a=exponent
  slope : k.κ=speed
  level : p.α=761/50000
  period : p.Q=3^18
  mean : 0.002113 ≤ p.μ 0

variable {k : Kernel} {p : k.Rule} {m n j r T M x y : ℕ}

theorem wave_bounds (m : ℕ) : 0 ≤ wave m ∧ wave m ≤ 1 := by
  refine ⟨(e_pos _).le,(e_mono (show -(speed*m)≤0 from neg_nonpos.mpr ?_)).trans_eq ?_⟩
  · unfold speed; positivity
  · simp [e]

theorem wave_step (m : ℕ) : wave (m+1) = wave m / e speed := by
  rw [wave,wave,div_eq_mul_inv,← e_neg,← e_add]
  congr 1
  push_cast
  ring

theorem band_grow (j : ℕ) : band (j+1) = 3*band j := by
  rw [band,band,pow_succ]; ring

theorem band_gt (x : ℕ) : x < band x := by
  induction x with
  | zero => decide
  | succ n ih => rw [band_grow]; omega

def depth (x : ℕ) := Nat.find (show ∃ t, x < band t from ⟨x,band_gt x⟩)

theorem depth_le (x : ℕ) : depth x ≤ x := Nat.find_min' _ (band_gt x)

theorem depth_iff : j < depth x ↔ band j ≤ x := by
  have hx : ∃ t, x < band t := ⟨x,band_gt x⟩
  refine ⟨fun h => le_of_not_gt (Nat.find_min hx h),fun h => ?_⟩
  have ha : x < band (depth x) := Nat.find_spec hx
  by_contra! hh
  exact (not_lt_of_ge h) (ha.trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0<3) hh)))

theorem depth_pos : 0 < depth x ↔ 3^23 ≤ x := by
  rw [depth_iff,band,pow_zero,mul_one]

def reserve (k : Kernel) (m n x : ℕ) :=
  wave m*(x:ℝ)^(-exponent)*k.gain n x 0

theorem reserve_nn (k : Kernel) (m n x : ℕ) : 0 ≤ reserve k m n x :=
  mul_nonneg (mul_nonneg (wave_bounds m).1 (by positivity))
    (k.val_nn n x (by decide) zero_le_one)

theorem reserve_cap (k : Kernel) (m n x : ℕ) :
    reserve k m n x ≤ wave m*(x:ℝ)^(-exponent)*k.value x 0 := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wave_bounds m).1 (by positivity))
  simpa only [Kernel.gain,min_self,mul_one] using k.val_cap n x (by decide : 0≤11) zero_le_one

theorem reserve_max (k : Kernel) (m n x : ℕ) :
    reserve k m n x ≤ wave m*(x:ℝ)^(-exponent) :=
  (reserve_cap k m n x).trans (mul_le_of_le_one_right
    (mul_nonneg (wave_bounds m).1 (by positivity)) (k.value_le x (by decide)))

theorem reserve_init (k : Kernel) (x : ℕ) :
    reserve k 0 0 x = (x:ℝ)^(-exponent)*k.value x 0 := by
  simp [reserve,wave,Kernel.gain,Kernel.val,show e 0=1 by simp [e]]

theorem settle (h : Law p) (ho : Odd x) (hu : x%3≠0) (m n : ℕ) :
    reserve k m (n+1) x ≤ ∑ y ∈ k.children 0 x, reserve k (m+1) n y := by
  have he := (k.dispatch (wave_bounds m).1 ho hu 0 n le_rfl).bound
  rw [Kernel.due,Kernel.G,h.rate,← k.val_physical ho hu] at he
  simp only [Kernel.tag,h.plain,Bool.false_eq_true,ite_false] at he
  refine he.trans_eq ?_
  apply sum_congr rfl
  intro y hy
  have hs := (k.mem.mp hy).1
  rw [Kernel.cash,Kernel.G,h.rate,h.slope,← k.val_physical hs.1 hs.2.1,reserve,wave_step,Kernel.gain]
  simp only [Kernel.tag,h.plain,Bool.false_eq_true,ite_false]

def Step (y : ℕ) : Prop := Odd y ∧ y%3≠0 ∧ Ray.valuation y ≤ 42

theorem Step.upper (s : Step y) (hh : collatzAccel y < 2^T) : y < roofAt T := by
  have he : 2^Ray.valuation y*collatzAccel y=3*y+1 := two_pow_mul_collatzAccel _
  have hp := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) s.2.2) hh.le
  rw [he,← pow_add,show 42+T=T+41+1 by omega,pow_succ] at hp
  unfold roofAt
  omega

inductive Arrive (T : ℕ) : ℕ → ℕ → Prop where
  | start {x : ℕ} (ho : Odd x) (hu : x%3≠0) (hl : 3^23≤x) (he : collatzAccel x < 3^23)
      (ht : x<2^500) : Arrive T 0 x
  | child {m y : ℕ} (prior : Arrive T m (collatzAccel y)) (low : 3^23 ≤ collatzAccel y)
      (high : collatzAccel y < 2^T) (ok : Step y) : Arrive T (m+1) y

theorem Arrive.odd (a : Arrive T m y) : Odd y := by
  cases a with
  | start ho => exact ho
  | child _ _ _ s => exact s.1

theorem Arrive.unit (a : Arrive T m y) : y%3 ≠ 0 := by
  cases a with
  | start _ hu => exact hu
  | child _ _ _ s => exact s.2.1

theorem Arrive.unique (a : Arrive T m y) (b : Arrive T n y) : m=n := by
  induction a generalizing n with
  | start _ _ _ he =>
    cases b with
    | start => rfl
    | child _ hl => exact ((not_lt_of_ge hl) he).elim
  | child _ hl _ _ ih =>
    cases b with
    | start _ _ _ he => exact ((not_lt_of_ge hl) he).elim
    | child h => exact congrArg Nat.succ (ih h)

theorem Arrive.finish (a : Arrive T m y) : collatzAccel^[m+1] y < 3^23 := by
  induction a with
  | start _ _ _ he => exact he
  | child _ _ _ _ ih => rw [Function.iterate_succ_apply]; exact ih

theorem Arrive.prefix (a : Arrive T m y) (hi : j≤m) :
    Arrive T (m-j) (collatzAccel^[j] y) ∧ (0<j → 3^23 ≤ collatzAccel^[j] y) := by
  induction j generalizing m y with
  | zero => exact ⟨a,fun h => by omega⟩
  | succ j ih =>
    cases a with
    | start => omega
    | child b hl _ _ =>
      rw [Function.iterate_succ_apply,Nat.succ_sub_succ_eq_sub]
      have hv := ih b (by omega)
      exact ⟨hv.1,fun _ => by cases j with
        | zero => exact hl
        | succ j => exact hv.2 (by omega)⟩

def age (T y : ℕ) := if h : ∃ m, Arrive T m y then Classical.choose h else 0

theorem Arrive.date (a : Arrive T m y) : age T y=m := by
  have he : ∃ n, Arrive T n y := ⟨m,a⟩
  rw [age,dite_eq_left he]
  exact (Classical.choose_spec he).unique a

def Active (T M x : ℕ) : Prop :=
  Arrive T (age T x) x ∧ 3^23 ≤ x ∧ x < 2^T ∧ age T x < M

def offered (k : Kernel) (T M x : ℕ) :=
  if Active T M x then reserve k (age T x) (depth x) x else 0

def paid (k : Kernel) (T M y : ℕ) :=
  if Active T M (collatzAccel y) ∧ Step y then
    reserve k (age T (collatzAccel y)+1) (depth (collatzAccel y)-1) y else 0

theorem balance (h : Law p) (T M : ℕ) :
    (∑ x ∈ range (roofAt T), offered k T M x) ≤
      ∑ y ∈ range (roofAt T), paid k T M y := by
  let A := (range (roofAt T)).filter (fun y => Active T M (collatzAccel y) ∧ Step y)
  have hs (y : ℕ) (hy : y∈A) : collatzAccel y ∈ range (roofAt T) :=
    mem_range.mpr ((mem_filter.mp hy).2.1.2.2.1.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : T≤T+41)))
  unfold paid
  rw [← sum_filter,← sum_fiberwise_of_maps_to (s:=A) (g:=collatzAccel) hs]
  apply sum_le_sum
  intro x _
  by_cases ha : Active T M x
  · have he : A.filter (fun y => collatzAccel y=x) = k.children 0 x := by
      ext y
      rw [mem_filter,mem_filter,k.mem]
      have hl : k.accepts 0 y ↔ Step y := by simp [Kernel.accepts,h.plain,Step]
      rw [hl]
      constructor
      · exact fun hy => ⟨hy.1.2.2,hy.2⟩
      · rintro ⟨hy,rfl⟩
        exact ⟨⟨mem_range.mpr (hy.upper ha.2.2.1),ha,hy⟩,rfl⟩
    have hp := depth_pos.mpr ha.2.1
    rw [offered,ite_eq_left ha,he]
    refine le_trans (b:=reserve k (age T x) (depth x-1+1) x)
      (by rw [Nat.sub_add_cancel hp]) ?_
    refine (settle h ha.1.odd ha.1.unit _ _).trans_eq ?_
    apply sum_congr rfl
    intro y hy
    rw [(k.mem.mp hy).2]
  · rw [offered,ite_eq_right ha]
    exact sum_nonneg fun _ _ => reserve_nn k _ _ _

#print axioms settle
#print axioms balance
end
end CollatzLocal.Narrow.DensityRoute.Port.River
end
