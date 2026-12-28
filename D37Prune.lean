module

public import D37PruneBase
public import D37PruneTable

/-! Charge a failed run by transporting a clipped potential through five doublings. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Prune

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 500000

variable {M C n x y : ℕ} {B : Finset ℕ} {w a : ℕ → ℕ}

def next (M x : ℕ) : ℕ := (2*x)%M

def failed (M : ℕ) (B : Finset ℕ) (x : ℕ) : Prop :=
  ∀ p ≤ 5, (2^p*x)%M ∈ B

def debt (M C : ℕ) (B : Finset ℕ) (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, x => if x ∈ B then min (a x) (C + debt M C B a i (next M x)) else 0

private theorem grows (n x : ℕ) : debt M C B a n x ≤ debt M C B a (n+1) x := by
  induction n generalizing x with
  | zero => simp [debt]
  | succ n ih =>
    change (if x ∈ B then min (a x) (C + debt M C B a n (next M x)) else 0) ≤
      (if x ∈ B then min (a x) (C + debt M C B a (n+1) (next M x)) else 0)
    split
    · exact min_le_min le_rfl (Nat.add_le_add_left (ih _) _)
    exact le_rfl

private theorem at_most (n x : ℕ) : debt M C B a n x ≤ a x := by
  cases n with
  | zero => simp [debt]
  | succ n =>
    rw [debt]
    split
    · exact min_le_left _ _
    exact Nat.zero_le _

private theorem shift (p x M : ℕ) :
    2^p * next M x % M = 2^(p+1) * x % M := by
  unfold next
  rw [pow_succ,mul_assoc,Nat.mul_mod (2^p) (2*x%M) M,Nat.mod_mod,← Nat.mul_mod]

private theorem full (hm : 0 < M) (ha : ∀ x, a x ≤ C + a (next M x))
    (hx : x < M) (hn : ∀ p < n, (2^p*x)%M ∈ B) :
    min (a x) (n*C) ≤ debt M C B a n x := by
  induction n generalizing x with
  | zero => simp [debt]
  | succ n ih =>
    have hb := hn 0 (by omega)
    rw [pow_zero,one_mul,Nat.mod_eq_of_lt hx] at hb
    have hu := ih (x := next M x) (Nat.mod_lt _ hm)
      (fun p hp => by rw [shift]; exact hn _ (by omega))
    have := ha x
    rw [debt, ite_eq_left hb, Nat.succ_mul]
    omega

private theorem next_inj (hm : Odd M) :
    Set.InjOn (next M) (↑(range M) : Set ℕ) := by
  obtain ⟨k,hk⟩ := hm
  intro x hx y hy he
  have hx' : x < M := mem_range.mp hx
  have hy' : y < M := mem_range.mp hy
  unfold next at he
  rcases lt_or_ge (2*x) M with h | h
  · rw [Nat.mod_eq_of_lt h] at he
    rcases lt_or_ge (2*y) M with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at he
      omega
    rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega : 2*y-M < M)] at he
    omega
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega : 2*x-M < M)] at he
  rcases lt_or_ge (2*y) M with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at he
    omega
  rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega : 2*y-M < M)] at he
  omega

open Classical in
theorem rotation_bound (hm : Odd M)
    (hs : ∀ x, a x ≤ 5*C ∧ a x + w x ≤ C + a (next M x)) (B : Finset ℕ) :
    ∑ x ∈ range M with failed M B x, w x ≤ B.card * C := by
  let d := debt M C B a 5
  have he : ∀ x, a x ≤ C + a (next M x) := fun x => (Nat.le_add_right _ _).trans (hs x).2
  have eq : (∑ x ∈ range M, d (next M x)) ≤ ∑ x ∈ range M, d x := by
    rw [← sum_image (next_inj hm)]
    refine sum_le_sum_of_subset (fun x hx => ?_)
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hm.pos)
  have row (x : ℕ) (hx : x ∈ range M) :
      (if failed M B x then w x else 0) + d x ≤
      (if x ∈ B then C else 0) + d (next M x) := by
    have hx' := mem_range.mp hx
    by_cases hf : failed M B x
    · have hb := hf 0 (by decide)
      rw [pow_zero, one_mul, Nat.mod_eq_of_lt hx'] at hb
      rw [ite_eq_left hf, ite_eq_left hb]
      have hp := full (C:=C) (n:=5) hm.pos he (Nat.mod_lt (2*x) hm.pos)
        (B:=B) (fun p h => by
          change 2^p * next M x % M ∈ B
          rw [shift]
          exact hf _ (by omega))
      change min (a (next M x)) (5*C) ≤ d (next M x) at hp
      rw [min_eq_left (hs _).1] at hp
      exact (Nat.add_le_add_left (at_most (M:=M) (C:=C) (B:=B) (a:=a) 5 x)
        (w x)).trans (by rw [add_comm]; exact (hs x).2.trans (Nat.add_le_add_left hp _))
    rw [ite_eq_right hf,zero_add]
    change (if x ∈ B then min (a x) (C + debt M C B a 4 (next M x)) else 0) ≤
      (if x ∈ B then C else 0) + debt M C B a 5 (next M x)
    by_cases hb : x ∈ B
    · rw [ite_eq_left hb,ite_eq_left hb]
      exact (min_le_right _ _).trans (Nat.add_le_add_left (grows 4 _) _)
    rw [ite_eq_right hb,ite_eq_right hb]
    exact Nat.zero_le _
  have ht := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,smul_eq_mul] at ht
  have hc : ((range M).filter fun x => x ∈ B).card ≤ B.card :=
    card_le_card fun _ hx => (mem_filter.mp hx).2
  exact Nat.le_of_add_le_add_right
    (ht.trans (Nat.add_le_add (Nat.mul_le_mul_right C hc) eq))

#print axioms rotation_bound
end CollatzLocal.Narrow.DensityRoute.Port.Prune
end


/-!
# Upper bounds on all lifts

A strict simultaneous comparison replaces a sequence of separate passes.
If every row is bounded by a common inflation, the strict margin reduces
that inflation by one integer unit. The initial row and nonunit classes
are handled directly.
-/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Prune

open Finset Table
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 500000

variable {V : ℕ → ℝ} {x i n : ℕ}

private theorem major_mod {x y : ℕ} (h : x % P = y % P) : major x = major y := by
  rw [major,major,h]

private theorem pot_mod {x y : ℕ} (h : x % P = y % P) : pot x = pot y := by
  rw [pot,pot,h]

attribute [local irreducible] major pot price

private theorem checked_at (x : ℕ) (hx : x % 3 ≠ 0) :
    0 < major x ∧ major x ≤ Q ∧ ((if x%3 = 1 then 5180000 else Q) ≤ major x ∨
      load (x%(3*P)) 42 + Q ≤ major x * Q) := by
  let r := x % P
  let z := x % (3*P)
  have ht := checked (Nat.mod_lt x (by decide : 0 < P))
  simp only [check, Bool.and_eq_true] at ht
  have hz : test z = true := by
    have he : z = r ∨ z = r+P ∨ z = r+2*P := by unfold z r P; omega
    rcases he with h|h|h
    · rw [h]; exact ht.1.1.1
    · rw [h]; exact ht.1.1.2
    rw [h]; exact ht.1.2
  have hm : z % 3 = x % 3 := Nat.mod_mod_of_dvd _ (dvd_mul_right 3 P)
  have hv : major z = major x := major_mod (Nat.mod_mod_of_dvd _ (dvd_mul_left P 3))
  rw [test,ite_eq_right (show z % 3 ≠ 0 by rwa [hm]),decide_eq_true_eq,hv,hm] at hz
  exact hz

theorem rotate (x : ℕ) :
    pot x ≤ 5*C ∧ pot x + fuel x ≤ C + pot (next (3^8972) x) := by
  have h := checked (Nat.mod_lt x (by decide : 0 < P))
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : P ∣ 3^8972 := by decide +kernel
  have he : 2*(x%P)%P = next (3^8972) x % P := by
    rw [next,Nat.mod_mod_of_dvd _ hp,Nat.mul_mod 2 (x%P) P,Nat.mod_mod,← Nat.mul_mod]
  have hh := h.2
  rw [fuel,pot_mod (Nat.mod_mod x P),major_mod (Nat.mod_mod x P),pot_mod he] at hh
  exact hh

theorem fuel_mod (x : ℕ) : fuel (x%3^8972) = fuel x := by
  have hp : P ∣ 3^8972 := by decide +kernel
  rw [fuel,fuel,major_mod (Nat.mod_mod_of_dvd _ hp)]

private theorem child (x i : ℕ) (h : 2^(i+1)*x%3 = 1) :
    term (x%(3*P)) i = price i * major ((2^(i+1)*x-1)/3) := by
  have ht : 2^(i+1)*(x%(3*P))%(3*P) = 2^(i+1)*x%(3*P) := by
    rw [Nat.mul_mod _ (x%(3*P)) (3*P),Nat.mod_mod,← Nat.mul_mod]
  have hz : 2^(i+1)*(x%(3*P))%3 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (dvd_mul_right 3 P),ht,Nat.mod_mod_of_dvd _ (dvd_mul_right 3 P), h]
  have hu : (2^(i+1)*(x%(3*P))/3)%P = ((2^(i+1)*x-1)/3)%P := by
    rw [show (2^(i+1)*x-1)/3 = (2^(i+1)*x)/3 by omega,
      ← Nat.mod_mul_right_div_self,ht,Nat.mod_mul_right_div_self]
  simp only [term,hz,ite_true,major_mod hu]

private theorem load_sum (x n : ℕ) : (load x n : ℝ) =
    ∑ i ∈ range n, (term x i : ℝ) := by
  induction n with
  | zero => simp [load]
  | succ n ih => rw [sum_range_succ,load,Nat.cast_add,ih]

private theorem gap_price (hi : i < 42) :
    (1067/1000:ℝ) * ((3:ℝ)/2^(i+1))^((19:ℝ)/20) * Q ≤ price i := by
  have h : (1067*(Q:ℝ))^20 * 3^19 ≤
      (1000*(price i:ℝ))^20 * 2^(19*(i+1)) := by exact_mod_cast prices i hi
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (20:ℕ) ≠ 0)).mp
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 3 / 2^(i+1)),
    show (19:ℝ)/20 * ↑(20:ℕ) = ↑(19:ℕ) by norm_num, Real.rpow_natCast,div_pow,div_pow]
  rw [mul_pow,mul_pow,Nat.mul_comm 19 (i+1), pow_mul] at h
  field_simp
  linarith only [h]

private theorem initial_one : (2:ℝ)^(-(19/20:ℝ)) ≤ 518/1000 := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_le_iff_one_le_mul₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (20:ℕ) ≠ 0)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (19:ℝ)/20 * ↑(20:ℕ) = ↑(19:ℕ) by norm_num, Real.rpow_natCast]
  norm_num

private def Fit (V : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ x, V x * (Q:ℝ)^2 ≤ (major x:ℝ) * (Q+(n:ℝ))

private theorem estimate (h : OneLift V) (hfit : Fit V n) (hx : x%3 ≠ 0) :
    V x * (Q:ℝ)^3 ≤ (load (x%(3*P)) 42:ℝ) * (Q+(n:ℝ)) := by
  refine (mul_le_mul_of_nonneg_right (h.step x hx) (by positivity : 0 ≤ (Q:ℝ)^3)).trans ?_
  rw [transfer,load_sum,mul_sum,sum_mul,sum_mul]
  refine sum_le_sum fun i hi => ?_
  split
  · rename_i he
    let y := (2^(i+1)*x-1)/3
    rw [child x i he,Nat.cast_mul]
    have hl := mul_le_mul (gap_price (mem_range.mp hi)) (hfit y)
      (mul_nonneg (h.nonneg y) (by positivity)) (Nat.cast_nonneg _)
    unfold y at hl
    linarith only [hl]
  simp only [mul_zero,zero_mul]
  positivity

private theorem improve (h : OneLift V) (hn : Fit V (n+1)) : Fit V n := by
  intro x
  by_cases hx : x % 3 = 0
  · rw [h.zero _ hx,zero_mul]
    positivity
  obtain ⟨_,hu,hi⟩ := checked_at x hx
  rcases hi with hi | hi
  · have hi' : V x * (Q:ℝ) ≤ major x := by
      split at hi
      · rename_i he
        have hc : (5180000:ℝ) ≤ major x := by exact_mod_cast hi
        rw [Q]; push_cast
        linarith only [hc,(h.one _ he).trans initial_one]
      have hc : (Q:ℝ) ≤ major x := by exact_mod_cast hi
      exact (mul_le_of_le_one_left (by positivity) (h.upper x)).trans hc
    linarith only [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α:=ℝ) Q),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (major x)) (Nat.cast_nonneg (α:=ℝ) n)]
  have hs := estimate h hn hx
  have hi' : (load (x%(3*P)) 42:ℝ) + Q ≤ major x * (Q:ℝ) := by exact_mod_cast hi
  have hu' : (major x:ℝ) ≤ Q := by exact_mod_cast hu
  have hp : (0:ℝ) < Q := by norm_num [Q]
  have hb := mul_le_mul_of_nonneg_right hi' (show 0 ≤ (Q:ℝ)+↑(n+1) by positivity)
  push_cast at hs hb
  apply le_of_mul_le_mul_right _ hp
  linarith only [hs,hb,mul_le_mul_of_nonneg_right hu' hp.le,
    mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) n),hp]

theorem profile (h : OneLift V) (x : ℕ) : V x * Q ≤ major x := by
  have start : Fit V (Q^2) := by
    intro y
    by_cases hy : y%3 = 0
    · rw [h.zero _ hy,zero_mul]
      positivity
    have h₁ : (1:ℝ) ≤ major y := by exact_mod_cast (show 1 ≤ major y from (checked_at y hy).1)
    rw [Nat.cast_pow]
    exact (mul_le_of_le_one_left (by positivity) (h.upper y)).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
        (le_mul_of_one_le_left (by positivity) h₁))
  have all (k : ℕ) : Fit V k → Fit V 0 := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun hk => ih (improve h hk)
  have hs := all _ start x
  rw [Nat.cast_zero,add_zero,pow_two,← mul_assoc] at hs
  exact le_of_mul_le_mul_right hs (by norm_num [Q])

theorem envelope {S : Finset ℕ} {v : ℕ → ℝ} (h : Envelope S v) (hx : x ∈ S) :
    v x * Q ≤ fuel (x % 3^8972) := by
  obtain ⟨V,hV,he⟩ := h
  rw [fuel_mod, fuel,Nat.cast_max]
  refine (mul_le_mul_of_nonneg_right (he _ hx) (Nat.cast_nonneg _)).trans ?_
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact max_le_max (profile hV x) (by norm_num [Q])

#print axioms profile
#print axioms rotate
#print axioms envelope
end
end CollatzLocal.Narrow.DensityRoute.Port.Prune
end


/-!
# Removing failed receivers from the physical crossing family

The cap on the exceptional fraction is a statement about unit residues.
The positional test applies per residue. Charging five future doublings
before removing the failed fibres gives a reciprocal mass estimate on
the survivors, preserving the last-high and accelerated-return dates.
-/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Prune

open Finset CollatzPosDens.Level.FixedTime Table
noncomputable section
open scoped Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 500000

variable {S B : Finset ℕ} {pay v : ℕ → ℝ} {x : ℕ}

def bad (B S : Finset ℕ) := S.filter (failed (3^8972) B)
def good (B S : Finset ℕ) := S.filter fun x => ¬ failed (3^8972) B x
def fibres (B : Finset ℕ) := (range (3^8972)).filter (failed (3^8972) B)
def weight (x : ℕ) : ℝ := (1:ℝ)/x * ((x:ℝ) / (2:ℝ)^14233)^((1:ℝ)/20)

private theorem ceil_pow {s : ℝ} {e m n : ℕ}
    (hs : s ≤ (m:ℝ) + e/200)
    (hn : 2^e * (1000:ℕ)^200 ≤ n^200) :
    (2:ℝ)^s ≤ 2^m * ((n:ℝ)/1000) := by
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (200:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (e:ℝ)/200 * ↑(200:ℕ) = (e:ℝ) by push_cast; ring,
    Real.rpow_natCast,div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast hn

private theorem point_price :
    (2:ℝ)^((69150458199:ℝ)/10^8) ≤ 2^691 * (1420/1000:ℝ) := by
  exact ceil_pow (m:=691) (n:=1420) (e:=101) (by norm_num) (by decide +kernel)

private theorem fail_price :
    (2:ℝ)^((69150458199:ℝ)/10^8-41/20) ≤ 2^689 * (1371/1000:ℝ) := by
  exact ceil_pow (m:=689) (n:=1371) (e:=91) (by norm_num) (by decide +kernel)

private theorem good_mass (h : Source.Crossings S pay v) :
    ∑ x ∈ good B S, pay x ≤ (2^691 * (1420/1000:ℝ)) * mass (good B S) := by
  rw [mass,Rat.cast_sum,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,← mul_div_assoc,mul_one]
  exact (h.point _ (mem_filter.mp hx).1).trans
    (div_le_div_of_nonneg_right point_price (Nat.cast_nonneg _))

private theorem bad_point (h : Source.Crossings S pay v) (hv : Envelope S v) (hx : x ∈ S) :
    pay x * Q ≤ (2^689 * (1371/1000:ℝ)) * (weight x * fuel (x%3^8972)) := by
  have hp : 0 ≤ weight x := by unfold weight; positivity
  have hl := mul_le_mul_of_nonneg_right (h.overshoot _ hx) (Nat.cast_nonneg (α:=ℝ) Q)
  have he := mul_le_mul_of_nonneg_left (envelope hv hx)
    (mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2)
       ((69150458199:ℝ)/10^8-41/20)) hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right fail_price
    (mul_nonneg hp (Nat.cast_nonneg _)))
  unfold weight at he ⊢
  simp only [div_eq_mul_inv] at hl he ⊢
  linarith only [hl,he]

private theorem failed_mod {M : ℕ} (h : failed M B x) : failed M B (x%M) := by
  intro p hp
  rw [Nat.mul_mod _ (x%M) M, Nat.mod_mod, ← Nat.mul_mod]
  exact h _ hp

private theorem sum_bad (h : Source.Crossings S pay v) (ha : ApertureBound) :
    ∑ x ∈ bad B S, weight x * fuel (x%3^8972) ≤
      (190476 : ℝ) / 10^6 / (3:ℝ)^8972 * (B.card * (C:ℝ)) := by
  have hf : ∀ x ∈ bad B S, x%3^8972 ∈ fibres B := fun _ hx =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),failed_mod (mem_filter.mp hx).2⟩
  have ho : Odd (3^8972) := (by decide : Odd 3).pow
  have hc : (∑ r ∈ fibres B, (fuel r : ℝ)) ≤ B.card * (C:ℝ) := by
    exact_mod_cast rotation_bound (w:=fuel) (a:=pot) (C:=C) ho rotate B
  rw [← sum_fiberwise_of_maps_to (g := fun x => x%3^8972) hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  have he := ha (bad B S) r (fun x hx => h.odd _ (mem_filter.mp hx).1)
    (fun x hx => h.height _ (mem_filter.mp hx).1)
    (fun x hx => h.last x (mem_filter.mp hx).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]; rfl))

private theorem total_charge (hb : Stage.fraction 8972 B ≤ Stage.finalCap) :
    (190476 : ℝ) / 10^6 / (3:ℝ)^8972 * (B.card * (C:ℝ)) ≤
      126984 / 10^6 * (714 / (1000 * 2^697)) * C := by
  have he : 3 * (B.card:ℝ) / (2 * 3^8972) ≤ 714 / (1000 * 2^697) := by
    unfold Stage.fraction Stage.finalCap at hb
    have h := (Rat.cast_le (K:=ℝ)).mpr hb
    push_cast at h
    exact h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 126984 / 10^6)) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

private theorem bad_mass (h : Source.Crossings S pay v) (hv : Envelope S v)
    (hb : Stage.fraction 8972 B ≤ Stage.finalCap) (ha : ApertureBound) :
    ∑ x ∈ bad B S, pay x ≤ (201023000:ℝ) / 10^12 := by
  have he := sum_le_sum (s:=bad B S) (fun _ hx => bad_point h hv (mem_filter.mp hx).1)
  rw [← sum_mul, ← mul_sum] at he
  have hc := he.trans (mul_le_mul_of_nonneg_left
    ((sum_bad (B:=B) h ha).trans (total_charge hb)) (by positivity))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Q by norm_num [Q])
  exact hc.trans (by norm_num [Q,C])

theorem prune (h : Source.Crossings S pay v) (hv : Envelope S v)
    (hb : Stage.fraction 8972 B ≤ Stage.finalCap) (ha : ApertureBound) :
    ∃ P : Finset ℕ, Supply B P := by
  have subset : good B S ⊆ S := filter_subset _ _
  refine ⟨good B S,?_,fun _ hx => h.unit _ (subset hx),fun _ hx => h.last _ (subset hx),?_,?_⟩
  · intro x hx
    obtain ⟨hl,hu⟩ := h.height x (subset hx)
    refine ⟨hl,?_,h.odd _ (subset hx),h.age _ (subset hx)⟩
    rw [← pow_add]
    exact hu
  · have he : (∑ x ∈ bad B S, pay x) + ∑ x ∈ good B S, pay x = ∑ x ∈ S, pay x :=
      sum_filter_add_sum_filter_not S (failed (3^8972) B) pay
    have hgood := good_mass (B:=B) h
    have hbad := bad_mass h hv hb ha
    have hp : 1 ≤ (2:ℝ)^708 * mass (good B S) := by
      linarith only [h.net,hgood,hbad,he]
    exact_mod_cast hp
  intro x hx
  have hn : ¬failed (3^8972) B x := (mem_filter.mp hx).2
  by_contra hc
  exact hn (fun i hi => Classical.byContradiction fun hh => hc ⟨i,hi,hh⟩)

#print axioms good_mass
#print axioms bad_mass
#print axioms prune
end
end CollatzLocal.Narrow.DensityRoute.Port.Prune
end
