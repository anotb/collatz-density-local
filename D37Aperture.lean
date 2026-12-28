module
public import DensityCross27
import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A discrete concavity bound for separated points. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Aperture
open Finset CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def root (A x : ℕ) : ℝ := ((x : ℝ)/A)^((1:ℝ)/20)
def pay (A x : ℕ) : ℝ := (1:ℝ)/x * root A x

variable {A M a x y : ℕ} {S : Finset ℕ}

theorem root_pow (A x : ℕ) : (root A x)^20 = (x:ℝ)/A := by
  unfold root
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem root_pos (ha : 0 < A) (hx : 0 < x) : 0 < root A x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem root_one (ha : 0 < A) (hx : A ≤ x) : 1 ≤ root A x := by
  have he : (1:ℝ) ≤ (x:ℝ)/A := (one_le_div (by exact_mod_cast ha : (0:ℝ)<A)).mpr
    (by exact_mod_cast hx)
  exact Real.one_le_rpow he (by norm_num)

theorem first (ha : 0 < A) (hx : A ≤ x) : pay A x ≤ (1:ℝ)/A := by
  have xa : (0:ℝ) < A := by exact_mod_cast ha
  have xx : (0:ℝ) < x := by exact_mod_cast ha.trans_le hx
  have he : (1:ℝ) ≤ (x:ℝ)/A := (one_le_div xa).mpr (by exact_mod_cast hx)
  have hz : root A x ≤ (x:ℝ)/A := Real.rpow_le_self_of_one_le he (by norm_num)
  calc
    pay A x ≤ (1:ℝ)/x * ((x:ℝ)/A) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by field_simp

theorem step (ha : 0 < A) (hx : 0 < x) (hy : 0 < y)
    (hgap : x+a*M ≤ y) :
    (a:ℝ)*M*pay A y ≤ 20*(root A y - root A x) := by
  have pa : (0:ℝ)<A := by exact_mod_cast ha
  have py : (0:ℝ)<y := by exact_mod_cast hy
  have fy := root_pos ha hy
  have fx := root_pos ha hx
  have h := one_add_mul_sub_le_pow (show -1 ≤ root A x / root A y by
    linarith only [div_pos fx fy]) 20
  rw [div_pow, root_pow, root_pow] at h
  rw [show ((x:ℝ)/A)/((y:ℝ)/A) = (x:ℝ)/y by field_simp] at h
  norm_num only [Nat.cast_ofNat] at h
  field_simp at h
  have hg : (x:ℝ)+(a:ℝ)*M ≤ y := by exact_mod_cast hgap
  unfold pay
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_right hg fy.le]

theorem root_mono (hxy : x ≤ y) : root A x ≤ root A y :=
  Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) (Nat.cast_nonneg A)) (by norm_num)

def Spaced (S : Finset ℕ) (a M : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → x + a*M ≤ y

theorem bill (ha : 0 < A) (S : Finset ℕ) :
    (∀ x ∈ S, A ≤ x) → Spaced S a M →
    ∀ u : ℝ, 1 ≤ u → (∀ x ∈ S, root A x ≤ u) →
    (a:ℝ)*M*(∑ x ∈ S, pay A x) ≤ (a:ℝ)*M*((1:ℝ)/A)+20*(u-1) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro _ _ u hu _
    rw [sum_empty, mul_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr hu))
  | insert y S lower ih =>
    intro lo gap u hu ub
    have hny : y ∉ S := fun h => (lower y h).false
    have mem : y ∈ insert y S := mem_insert_self .. 
    have ly := lo y mem
    have uy := ub y mem
    rw [sum_insert hny]
    rcases S.eq_empty_or_nonempty with he | hs
    · rw [he, sum_empty, add_zero]
      exact (mul_le_mul_of_nonneg_left (first ha ly) (by positivity)).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr hu)))
    let x := S.max' hs
    have mx : x ∈ S := S.max'_mem hs
    have lx := lo x (mem_insert_of_mem mx)
    have gh : Spaced S a M := fun _ hp _ hq =>
      gap _ (mem_insert_of_mem hp) _ (mem_insert_of_mem hq)
    have h := ih (fun z hz => lo z (mem_insert_of_mem hz)) gh (root A x)
      (root_one ha lx) (fun z hz => root_mono (S.le_max' z hz))
    have d := step ha (ha.trans_le lx) (ha.trans_le ly)
      (gap x (mem_insert_of_mem mx) y mem (lower x mx))
    linarith only [h, d, uy]

def scale : ℕ := 1000000000
def fee : ℕ := 148583

def Quote (S : Finset ℕ) (A M cost : ℕ) : Prop :=
  (scale:ℝ)*M*(∑ x ∈ S, pay A x) ≤ cost

variable {p q k cost : ℕ}

theorem upper (ha : 0 < A) (hq : 0 < q) (cap : q*x < p*A)
    (hk : p*scale^20 ≤ q*(scale+k)^20) :
    root A x ≤ ((scale:ℝ)+k)/scale := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have he : x*scale^20 ≤ A*(scale+k)^20 := by
    apply Nat.le_of_mul_le_mul_left _ hq
    calc
      _ = (q*x)*scale^20 := by ring
      _ ≤ (p*A)*scale^20 := Nat.mul_le_mul_right _ cap.le
      _ = A*(p*scale^20) := by ring
      _ ≤ A*(q*(scale+k)^20) := Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  have hu : 0 ≤ root A x := Real.rpow_nonneg (by positivity) _
  apply (pow_le_pow_iff_left₀ hu (by positivity) (by decide : (20:ℕ) ≠ 0)).mp
  rw [root_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (A:ℝ)]
  exact_mod_cast he

theorem stopPrice (ha : 0 < A) (ha' : 0 < a) (hq : 0 < q)
    (hm : scale*M ≤ fee*A) (lo : ∀ x ∈ S, A ≤ x) (gap : Spaced S a M)
    (cap : ∀ x ∈ S, q*x < p*A) (hk : p*scale^20 ≤ q*(scale+k)^20)
    (hc : a*fee+20*k ≤ a*cost) :
    Quote S A M cost := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have pa : 0 < (A:ℝ) := by exact_mod_cast ha
  have er : (scale:ℝ)*M/A ≤ fee :=
    (div_le_iff₀ pa).mpr (by exact_mod_cast hm)
  have hu : 1 ≤ ((scale:ℝ)+k)/scale :=
    (one_le_div hs).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h := bill ha S lo gap _ hu (fun x hx => upper ha hq (cap x hx) hk)
  unfold Quote
  apply le_of_mul_le_mul_left _ (by exact_mod_cast ha' : 0 < (a:ℝ))
  calc
    _ = (scale:ℝ)*((a:ℝ)*M*(∑ x ∈ S, pay A x)) := by ring
    _ ≤ (scale:ℝ)*((a:ℝ)*M*((1:ℝ)/A)+20*(((scale:ℝ)+k)/scale-1)) :=
      mul_le_mul_of_nonneg_left h hs.le
    _ = (a:ℝ)*((scale:ℝ)*M/A)+20*(k:ℝ) := by field_simp; ring
    _ ≤ (a:ℝ)*fee+20*(k:ℝ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left er (Nat.cast_nonneg _)) le_rfl
    _ ≤ _ := by exact_mod_cast hc

#print axioms step
#print axioms bill
#print axioms stopPrice

variable {b P Q d z i j c : ℕ} {V : Finset ℕ}

structure Stripe (S : Finset ℕ) (A M a b p q d : ℕ) : Prop where
  first : ∀ x ∈ S, A ≤ x
  cap : ∀ x ∈ S, q*x < p*A
  last : ∀ x ∈ S, ∀ n, 0 < n → Odd (tmap^[n] x) → tmap^[n] x < A
  rise : ∀ x ∈ S, b*x ≤ a*tmap^[d] x
  parity : (b*M)%2=1
  pair : ∀ x ∈ S, ∀ y ∈ S, x < y →
    ∃ k, 0 < k ∧ y=x+a*M*k ∧ tmap^[d] y=tmap^[d] x+b*M*k

theorem Stripe.spacing (g : Stripe S A M a b p q d) : Spaced S a M := by
  intro x hx y hy h
  obtain ⟨k,hk,h₁,_⟩ := g.pair x hx y hy h
  rw [h₁]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hk) x

theorem doubled (h : (b*M)%2 = 1) (eq : y=x+b*M*k)
    (hy : y%2=x%2) : k = 2*(k/2) := by
  have e : y%2 = (x%2+k%2)%2 := by
    rw [eq,Nat.add_mod,Nat.mul_mod (b*M),h,one_mul,Nat.mod_mod]
  omega

theorem Stripe.push (g : Stripe S A M a b p q d) (sub : V ⊆ S)
    (bit : ∀ x ∈ V, tmap^[d] x % 2 = i)
    (lin : ∀ t, t%2=i → 2*tmap t = c*t+i)
    (par : c%2=1)
    (lim : ∀ x ∈ V, Q*x < P*A) : Stripe V A M (2*a) (c*b) P Q (d+1) := by
  refine ⟨fun x hx => g.first x (sub hx),lim,fun x hx => g.last x (sub hx),?_,?_,?_⟩
  · intro x hx
    have h := g.rise x (sub hx)
    rw [Function.iterate_succ_apply']
    calc
      c*b*x = c*(b*x) := by ring
      _ ≤ c*(a*tmap^[d] x) := Nat.mul_le_mul_left c h
      _ = a*(c*tmap^[d] x) := by ring
      _ ≤ a*(2*tmap (tmap^[d] x)) := Nat.mul_le_mul_left a (by have := lin _ (bit x hx); omega)
      _ = _ := by ring
  · rw [Nat.mul_assoc, Nat.mul_mod, par, g.parity]
  intro x hx y hy lt
  obtain ⟨l,hl,xy,hf⟩ := g.pair x (sub hx) y (sub hy) lt
  have he := doubled g.parity hf ((bit y hy).trans (bit x hx).symm)
  refine ⟨l/2, by omega, ?_, ?_⟩
  · calc
      y = x+a*M*(2*(l/2)) := by rw [← he,xy]
      _ = _ := by ring
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [lin _ (bit y hy), mul_add 2 (tmap (tmap^[d] x)), lin _ (bit x hx)]
  have hf' : tmap^[d] y = tmap^[d] x+b*M*(2*(l/2)) := by rw [← he,hf]
  rw [hf']
  ring

theorem evenStep (t : ℕ) (ht : t%2=0) : 2*tmap t=1*t+0 := by
  rw [tmap, ite_eq_left ht]
  omega

theorem oddStep (t : ℕ) (ht : t%2=1) : 2*tmap t=3*t+1 := by
  rw [tmap, ite_eq_right (by omega)]
  omega

def Claim (a b p q z : ℕ) : Prop :=
  ∀ {S : Finset ℕ} {A M d : ℕ}, 0 < A → scale*M ≤ fee*A → 0 < d →
    Stripe S A M a b p q d → Quote S A M z

theorem leaf (ha : 0 < a) (hq : 0 < q) (hk : p*scale^20 ≤ q*(scale+k)^20)
    (hc : a*fee+20*k ≤ a*z) : Claim a b p q z := by
  intro S A M d hA hm _ g
  exact stopPrice hA ha hq hm g.first g.spacing g.cap hk hc

theorem blocked (h : p ≤ q) : Claim a b p q 0 := by
  intro S A M d _ _ _ g
  have he : S=∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact (g.cap x hx).not_ge (Nat.mul_le_mul h (g.first x hx))
  simp [Quote, he]

theorem merge (ha : 0 < a) (pick : (P=p ∧ Q=q) ∨ (P=a ∧ Q=b))
    (left : Claim (2*a) b p q i) (right : Claim (2*a) (3*b) P Q j) :
    Claim a b p q (i+j) := by
  intro S A M d hA hm hd g
  let R := S.filter fun x => tmap^[d] x % 2 = 1
  let L := S.filter fun x => ¬ tmap^[d] x % 2 = 1
  have l : Stripe L A M (2*a) b p q (d+1) := by
    have ll := g.push (V:=L) (filter_subset ..)
      (fun x hx => show tmap^[d] x % 2 = 0 by have := (mem_filter.mp hx).2; omega)
      evenStep (by decide) (fun x hx => g.cap x (mem_filter.mp hx).1)
    simpa only [one_mul] using ll
  have r : Stripe R A M (2*a) (3*b) P Q (d+1) := by
    refine g.push (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2) oddStep (by decide) ?_
    intro x hx
    obtain ⟨hs,ho⟩ := mem_filter.mp hx
    rcases pick with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact g.cap x hs
    exact lt_of_le_of_lt (g.rise x hs)
      (Nat.mul_lt_mul_of_pos_left (g.last x hs d hd (Nat.odd_iff.mpr ho)) ha)
  have pr := right hA hm (by omega) r
  have pl := left hA hm (by omega) l
  have split : (∑ x ∈ R, pay A x)+(∑ x ∈ L, pay A x) = ∑ x ∈ S, pay A x :=
    sum_filter_add_sum_filter_not S (fun x => tmap^[d] x % 2 = 1) (pay A)
  unfold Quote at *
  rw [← split, mul_add, Nat.cast_add, add_comm (i:ℝ)]
  exact add_le_add pr pl

#print axioms Stripe.push
#print axioms merge
#print axioms leaf

private theorem piece0 : Claim 262144 3 2199023255552 1 388227 :=
  leaf (k:=3141059696) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece1 : Claim 262144 9 131072 3 202459 :=
  leaf (k:=706158734) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece2 : Claim 131072 3 2199023255552 1 590686 :=
  merge (P:=131072) (Q:=3) (i:=388227) (j:=202459) (by decide) (by decide) piece0 piece1

private theorem piece3 : Claim 131072 9 65536 3 247467 :=
  leaf (k:=648040704) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece4 : Claim 65536 3 2199023255552 1 838153 :=
  merge (P:=65536) (Q:=3) (i:=590686) (j:=247467) (by decide) (by decide) piece2 piece3

private theorem piece5 : Claim 65536 9 32768 3 329218 :=
  leaf (k:=591902388) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece6 : Claim 32768 3 2199023255552 1 1167371 :=
  merge (P:=32768) (Q:=3) (i:=838153) (j:=329218) (by decide) (by decide) piece4 piece5

private theorem piece7 : Claim 32768 9 16384 3 476755 :=
  leaf (k:=537676348) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece8 : Claim 16384 3 2199023255552 1 1644126 :=
  merge (P:=16384) (Q:=3) (i:=1167371) (j:=476755) (by decide) (by decide) piece6 piece7

private theorem piece9 : Claim 16384 9 8192 3 740988 :=
  leaf (k:=485297447) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece10 : Claim 8192 3 2199023255552 1 2385114 :=
  merge (P:=8192) (Q:=3) (i:=1644126) (j:=740988) (by decide) (by decide) piece8 piece9

private theorem piece11 : Claim 8192 9 4096 3 1209870 :=
  leaf (k:=434702763) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece12 : Claim 4096 3 2199023255552 1 3594984 :=
  merge (P:=4096) (Q:=3) (i:=2385114) (j:=1209870) (by decide) (by decide) piece10 piece11

private theorem piece13 : Claim 4096 9 2048 3 2032526 :=
  leaf (k:=385831520) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece14 : Claim 2048 3 2199023255552 1 5627510 :=
  merge (P:=2048) (Q:=3) (i:=3594984) (j:=2032526) (by decide) (by decide) piece12 piece13

private theorem piece15 : Claim 2048 9 1024 3 3455468 :=
  leaf (k:=338625011) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece16 : Claim 1024 3 2199023255552 1 9082978 :=
  merge (P:=1024) (Q:=3) (i:=5627510) (j:=3455468) (by decide) (by decide) piece14 piece15

private theorem piece17 : Claim 2048 9 512 3 3010171 :=
  leaf (k:=293026529) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece18 : Claim 2048 27 1024 9 2756753 :=
  leaf (k:=267076606) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece19 : Claim 1024 9 512 3 5766924 :=
  merge (P:=1024) (Q:=9) (i:=3010171) (j:=2756753) (by decide) (by decide) piece17 piece18

private theorem piece20 : Claim 512 3 2199023255552 1 14849902 :=
  merge (P:=512) (Q:=3) (i:=9082978) (j:=5766924) (by decide) (by decide) piece16 piece19

private theorem piece21 : Claim 1024 9 256 3 5011499 :=
  leaf (k:=248981299) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece22 : Claim 2048 27 512 9 2335257 :=
  leaf (k:=223915325) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece23 : Claim 2048 81 1024 27 2095384 :=
  leaf (k:=199352404) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece24 : Claim 1024 27 512 9 4430641 :=
  merge (P:=1024) (Q:=27) (i:=2335257) (j:=2095384) (by decide) (by decide) piece22 piece23

private theorem piece25 : Claim 512 9 256 3 9442140 :=
  merge (P:=512) (Q:=9) (i:=5011499) (j:=4430641) (by decide) (by decide) piece21 piece24

private theorem piece26 : Claim 256 3 2199023255552 1 24292042 :=
  merge (P:=256) (Q:=3) (i:=14849902) (j:=9442140) (by decide) (by decide) piece20 piece25

private theorem piece27 : Claim 512 9 128 3 8212506 :=
  leaf (k:=206436411) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece28 : Claim 1024 27 256 9 3707651 :=
  leaf (k:=182224276) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece29 : Claim 2048 81 512 27 1696416 :=
  leaf (k:=158498058) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece30 : Claim 2048 243 1024 81 1469365 :=
  leaf (k:=135248004) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece31 : Claim 1024 81 512 27 3165781 :=
  merge (P:=1024) (Q:=81) (i:=1696416) (j:=1469365) (by decide) (by decide) piece29 piece30

private theorem piece32 : Claim 512 27 256 9 6873432 :=
  merge (P:=512) (Q:=27) (i:=3707651) (j:=3165781) (by decide) (by decide) piece28 piece31

private theorem piece33 : Claim 256 9 128 3 15085938 :=
  merge (P:=256) (Q:=9) (i:=8212506) (j:=6873432) (by decide) (by decide) piece27 piece32

private theorem piece34 : Claim 128 3 2199023255552 1 39377980 :=
  merge (P:=128) (Q:=3) (i:=24292042) (j:=15085938) (by decide) (by decide) piece26 piece33

private theorem piece35 : Claim 256 9 64 3 13065830 :=
  leaf (k:=165340758) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece36 : Claim 512 27 128 9 5693637 :=
  leaf (k:=141953377) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece37 : Claim 1024 81 256 27 2473493 :=
  leaf (k:=119035361) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece38 : Claim 2048 243 512 81 1091721 :=
  leaf (k:=96577290) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece39 : Claim 2048 729 1024 243 876805 :=
  leaf (k:=74569932) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece40 : Claim 1024 243 512 81 1968526 :=
  merge (P:=1024) (Q:=243) (i:=1091721) (j:=876805) (by decide) (by decide) piece38 piece39

private theorem piece41 : Claim 512 81 256 27 4442019 :=
  merge (P:=512) (Q:=81) (i:=2473493) (j:=1968526) (by decide) (by decide) piece37 piece40

private theorem piece42 : Claim 256 27 128 9 10135656 :=
  merge (P:=256) (Q:=27) (i:=5693637) (j:=4442019) (by decide) (by decide) piece36 piece41

private theorem piece43 : Claim 128 9 64 3 23201486 :=
  merge (P:=128) (Q:=9) (i:=13065830) (j:=10135656) (by decide) (by decide) piece35 piece42

private theorem piece44 : Claim 64 3 2199023255552 1 62579466 :=
  merge (P:=64) (Q:=3) (i:=39377980) (j:=23201486) (by decide) (by decide) piece34 piece43

private theorem piece45 : Claim 256 9 32 3 9964597 :=
  leaf (k:=125644973) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece46 : Claim 512 27 32 3 5056590 :=
  leaf (k:=125644973) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece47 : Claim 256 27 32 3 9498609 :=
  merge (P:=256) (Q:=27) (i:=5056590) (j:=4442019) (by decide) (by decide) piece46 piece41

private theorem piece48 : Claim 128 9 32 3 19463206 :=
  merge (P:=32) (Q:=3) (i:=9964597) (j:=9498609) (by decide) (by decide) piece45 piece47

private theorem piece49 : Claim 256 27 64 9 8199697 :=
  leaf (k:=103054253) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece50 : Claim 512 81 128 27 3309400 :=
  leaf (k:=80916909) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece51 : Claim 1024 243 256 81 1305299 :=
  leaf (k:=59223842) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece52 : Claim 2048 729 512 243 519347 :=
  leaf (k:=37966136) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece53 : Claim 4096 2187 1024 729 232251 :=
  leaf (k:=17135053) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece54 : Claim 4096 6561 2048 2187 0 :=
  blocked (by decide)

private theorem piece55 : Claim 2048 2187 1024 729 232251 :=
  merge (P:=2048) (Q:=2187) (i:=232251) (j:=0) (by decide) (by decide) piece53 piece54

private theorem piece56 : Claim 1024 729 512 243 751598 :=
  merge (P:=1024) (Q:=729) (i:=519347) (j:=232251) (by decide) (by decide) piece52 piece55

private theorem piece57 : Claim 512 243 256 81 2056897 :=
  merge (P:=512) (Q:=243) (i:=1305299) (j:=751598) (by decide) (by decide) piece51 piece56

private theorem piece58 : Claim 256 81 128 27 5366297 :=
  merge (P:=256) (Q:=81) (i:=3309400) (j:=2056897) (by decide) (by decide) piece50 piece57

private theorem piece59 : Claim 128 27 64 9 13565994 :=
  merge (P:=128) (Q:=27) (i:=8199697) (j:=5366297) (by decide) (by decide) piece49 piece58

private theorem piece60 : Claim 64 9 32 3 33029200 :=
  merge (P:=64) (Q:=9) (i:=19463206) (j:=13565994) (by decide) (by decide) piece48 piece59

private theorem piece61 : Claim 32 3 2199023255552 1 95608666 :=
  merge (P:=32) (Q:=3) (i:=62579466) (j:=33029200) (by decide) (by decide) piece44 piece60

private theorem piece62 : Claim 128 9 16 3 13789423 :=
  leaf (k:=87301373) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece63 : Claim 256 27 16 3 6969003 :=
  leaf (k:=87301373) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece64 : Claim 128 27 16 3 12335300 :=
  merge (P:=128) (Q:=27) (i:=6969003) (j:=5366297) (by decide) (by decide) piece63 piece58

private theorem piece65 : Claim 64 9 16 3 26124723 :=
  merge (P:=16) (Q:=3) (i:=13789423) (j:=12335300) (by decide) (by decide) piece62 piece64

private theorem piece66 : Claim 256 27 32 9 5264222 :=
  leaf (k:=65480176) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece67 : Claim 512 81 32 9 2706403 :=
  leaf (k:=65480176) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece68 : Claim 256 81 32 9 4763300 :=
  merge (P:=256) (Q:=81) (i:=2706403) (j:=2056897) (by decide) (by decide) piece67 piece57

private theorem piece69 : Claim 128 27 32 9 10027522 :=
  merge (P:=32) (Q:=9) (i:=5264222) (j:=4763300) (by decide) (by decide) piece66 piece68

private theorem piece70 : Claim 256 81 64 27 3593655 :=
  leaf (k:=44096911) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece71 : Claim 512 243 128 81 1052599 :=
  leaf (k:=23142789) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece72 : Claim 1024 729 256 243 199544 :=
  leaf (k:=2609199) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece73 : Claim 1024 2187 512 729 0 :=
  blocked (by decide)

private theorem piece74 : Claim 512 729 256 243 199544 :=
  merge (P:=512) (Q:=729) (i:=199544) (j:=0) (by decide) (by decide) piece72 piece73

private theorem piece75 : Claim 256 243 128 81 1252143 :=
  merge (P:=256) (Q:=243) (i:=1052599) (j:=199544) (by decide) (by decide) piece71 piece74

private theorem piece76 : Claim 128 81 64 27 4845798 :=
  merge (P:=128) (Q:=81) (i:=3593655) (j:=1252143) (by decide) (by decide) piece70 piece75

private theorem piece77 : Claim 64 27 32 9 14873320 :=
  merge (P:=64) (Q:=27) (i:=10027522) (j:=4845798) (by decide) (by decide) piece69 piece76

private theorem piece78 : Claim 32 9 16 3 40998043 :=
  merge (P:=32) (Q:=9) (i:=26124723) (j:=14873320) (by decide) (by decide) piece65 piece77

private theorem piece79 : Claim 16 3 2199023255552 1 136606709 :=
  merge (P:=16) (Q:=3) (i:=95608666) (j:=40998043) (by decide) (by decide) piece61 piece78

private theorem piece80 : Claim 64 9 8 3 15856051 :=
  leaf (k:=50263897) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece81 : Claim 128 27 8 3 8002317 :=
  leaf (k:=50263897) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece82 : Claim 64 27 8 3 12848115 :=
  merge (P:=64) (Q:=27) (i:=8002317) (j:=4845798) (by decide) (by decide) piece81 piece76

private theorem piece83 : Claim 32 9 8 3 28704166 :=
  merge (P:=8) (Q:=3) (i:=15856051) (j:=12848115) (by decide) (by decide) piece80 piece82

private theorem piece84 : Claim 128 27 16 9 4708897 :=
  leaf (k:=29186009) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece85 : Claim 256 81 16 9 2428740 :=
  leaf (k:=29186009) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece86 : Claim 128 81 16 9 3680883 :=
  merge (P:=128) (Q:=81) (i:=2428740) (j:=1252143) (by decide) (by decide) piece85 piece75

private theorem piece87 : Claim 64 27 16 9 8389780 :=
  merge (P:=16) (Q:=9) (i:=4708897) (j:=3680883) (by decide) (by decide) piece84 piece86

private theorem piece88 : Claim 128 81 32 27 1481574 :=
  leaf (k:=8531137) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece89 : Claim 128 243 64 81 0 :=
  blocked (by decide)

private theorem piece90 : Claim 64 81 32 27 1481574 :=
  merge (P:=64) (Q:=81) (i:=1481574) (j:=0) (by decide) (by decide) piece88 piece89

private theorem piece91 : Claim 32 27 16 9 9871354 :=
  merge (P:=32) (Q:=27) (i:=8389780) (j:=1481574) (by decide) (by decide) piece87 piece90

private theorem piece92 : Claim 16 9 8 3 38575520 :=
  merge (P:=16) (Q:=9) (i:=28704166) (j:=9871354) (by decide) (by decide) piece83 piece91

private theorem piece93 : Claim 8 3 2199023255552 1 175182229 :=
  merge (P:=8) (Q:=3) (i:=136606709) (j:=38575520) (by decide) (by decide) piece79 piece92

private theorem piece94 : Claim 32 9 4 3 9203617 :=
  leaf (k:=14488053) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece95 : Claim 128 27 4 3 2412342 :=
  leaf (k:=14488053) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece96 : Claim 256 81 4 3 1280463 :=
  leaf (k:=14488053) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece97 : Claim 512 243 4 3 714523 :=
  leaf (k:=14488053) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem piece98 : Claim 256 243 4 3 914067 :=
  merge (P:=256) (Q:=243) (i:=714523) (j:=199544) (by decide) (by decide) piece97 piece74

private theorem piece99 : Claim 128 81 4 3 2194530 :=
  merge (P:=4) (Q:=3) (i:=1280463) (j:=914067) (by decide) (by decide) piece96 piece98

private theorem piece100 : Claim 64 27 4 3 4606872 :=
  merge (P:=4) (Q:=3) (i:=2412342) (j:=2194530) (by decide) (by decide) piece95 piece99

private theorem piece101 : Claim 32 27 4 3 6088446 :=
  merge (P:=32) (Q:=27) (i:=4606872) (j:=1481574) (by decide) (by decide) piece100 piece90

private theorem piece102 : Claim 16 9 4 3 15292063 :=
  merge (P:=4) (Q:=3) (i:=9203617) (j:=6088446) (by decide) (by decide) piece94 piece101

private theorem piece103 : Claim 16 27 8 9 0 :=
  blocked (by decide)

private theorem piece104 : Claim 8 9 4 3 15292063 :=
  merge (P:=8) (Q:=9) (i:=15292063) (j:=0) (by decide) (by decide) piece102 piece103

private theorem piece105 : Claim 4 3 2199023255552 1 190474292 :=
  merge (P:=4) (Q:=3) (i:=175182229) (j:=15292063) (by decide) (by decide) piece93 piece104

private theorem piece106 : Claim 4 9 2 3 0 :=
  blocked (by decide)

private theorem piece107 : Claim 2 3 2199023255552 1 190474292 :=
  merge (P:=2) (Q:=3) (i:=190474292) (j:=0) (by decide) (by decide) piece105 piece106

theorem initial {T r : ℕ} (hm : M%2=1) (hodd : ∀ x ∈ S, Odd x)
    (hheight : ∀ x ∈ S, 2^T ≤ x ∧ x < 2^(T+41)) (hlast : LastHigh S T) :
    Stripe (S.filter fun x => x%M=r) (2^T) M 2 3 2199023255552 1 1 := by
  let V := S.filter fun x => x%M=r
  have g : Stripe V (2^T) M 1 1 2199023255552 1 0 := by
    refine ⟨fun x hx => (hheight x (mem_filter.mp hx).1).1,?_,?_,?_,by simpa only [one_mul] using hm,?_⟩
    · intro x hx
      have h := (hheight x (mem_filter.mp hx).1).2
      rw [add_comm T 41, pow_add] at h
      rw [one_mul]
      exact h
    · intro x hx n hn ho
      have mem := (mem_filter.mp hx).1
      exact Nat.lt_of_not_ge fun z => no_later_source hlast mem (hodd x mem) ho z hn rfl
    · intro x _
      exact le_rfl
    intro x hx y hy lt
    have eq : x ≡ y [MOD M] := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    obtain ⟨k,hk⟩ := eq.dvd'
    have hk' : 0 < k := by
      by_contra! zero
      rw [show k=0 by omega,mul_zero] at hk
      omega
    have yes : y=x+1*M*k := by rw [one_mul]; omega
    exact ⟨k,hk',yes,yes⟩
  have f : Stripe V (2^T) M (2*1) (3*1) 2199023255552 1 (0+1) :=
    g.push (by exact Subset.rfl) (fun x hx => Nat.odd_iff.mp (hodd x (mem_filter.mp hx).1))
      oddStep (by decide) g.cap
  exact f

theorem unpack (hm : 0 < M) (h : Quote S A M 190474292) :
    (∑ x ∈ S, pay A x) ≤ (190476:ℝ) / 10^6 / M := by
  have pos : 0 < (M:ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ pos]
  unfold Quote scale at h
  push_cast at h
  linarith only [h]

theorem bound (S : Finset ℕ) (r : ℕ)
    (hodd : ∀ x ∈ S, Odd x)
    (hheight : ∀ x ∈ S, 2^14233 ≤ x ∧ x < 2^14274)
    (hlast : LastHigh S 14233) :
    (∑ x ∈ S with x % 3^8972 = r,
      (1 : ℝ) / x * ((x:ℝ)/(2:ℝ)^14233)^((1:ℝ)/20)) ≤
      (190476 : ℝ) / 10^6 / (3:ℝ)^8972 := by
  have h := initial (r:=r) (M:=3^8972) (T:=14233) (by decide +kernel) hodd hheight hlast
  have z := piece107 (by positivity) (by decide +kernel) (by decide) h
  have o := unpack (by positivity) z
  simpa only [pay, root, Nat.cast_pow, Nat.cast_ofNat] using o

#print axioms initial
#print axioms bound
end
end CollatzLocal.Narrow.DensityRoute.Port.Aperture
end
