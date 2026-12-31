module
public import D37DeltaWinterCharge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Adaptive cutoffs. All heights, counts and tilting ratios
are tested by integer comparisons. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Brook
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LowProof
open Pulse (first Funded rich sparsity stopping_fee)
open Frost (c β D g)
set_option maxHeartbeats 22000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 250000

structure Row where
  m : ℕ
  H : ℕ
  h : ℕ
  l : ℕ
  s : ℕ
  a : ℕ
  b : ℕ
  k : ℕ
  i : Fin 13

def row (j : Fin 33) : Row :=
  match j.val with
  | 0 => ⟨30500,840,0,0,840,1,1,0,1⟩
  | 1 => ⟨31000,959,500,840,912,17,14,6,1⟩
  | 2 => ⟨31600,1080,600,959,1072,14,11,11,1⟩
  | 3 => ⟨32200,1181,600,1080,1052,4,3,15,1⟩
  | 4 => ⟨32900,1291,700,1181,1220,35,26,19,1⟩
  | 5 => ⟨33700,1408,800,1291,1385,26,19,24,1⟩
  | 6 => ⟨34500,1509,800,1408,1369,31,22,28,1⟩
  | 7 => ⟨35400,1622,900,1509,1540,31,22,31,1⟩
  | 8 => ⟨36400,1745,1000,1622,1708,24,17,36,2⟩
  | 9 => ⟨37500,1879,1100,1745,1878,24,17,40,2⟩
  | 10 => ⟨38600,1998,1100,1879,1863,36,25,44,2⟩
  | 11 => ⟨39800,2129,1200,1998,2033,36,25,48,2⟩
  | 12 => ⟨41100,2270,1300,2129,2202,36,25,52,2⟩
  | 13 => ⟨42500,2419,1400,2270,2368,13,9,57,2⟩
  | 14 => ⟨44000,2575,1500,2419,2534,29,20,62,2⟩
  | 15 => ⟨45600,2743,1600,2575,2704,29,20,66,3⟩
  | 16 => ⟨47300,2918,1700,2743,2870,16,11,71,3⟩
  | 17 => ⟨49100,3101,1800,2918,3036,16,11,76,3⟩
  | 18 => ⟨51000,3291,1900,3101,3202,35,24,81,3⟩
  | 19 => ⟨53000,3489,2000,3291,3368,19,13,86,4⟩
  | 20 => ⟨55100,3694,2100,3489,3534,22,15,91,4⟩
  | 21 => ⟨57400,3927,2300,3694,3879,35,24,97,4⟩
  | 22 => ⟨59800,4165,2400,3927,4042,19,13,103,5⟩
  | 23 => ⟨62400,4432,2600,4165,4388,16,11,109,5⟩
  | 24 => ⟨65100,4702,2700,4432,4550,35,24,115,5⟩
  | 25 => ⟨68000,4997,2900,4702,4892,16,11,122,6⟩
  | 26 => ⟨71100,5321,3100,4997,5238,29,20,128,6⟩
  | 27 => ⟨74400,5670,3300,5321,5580,29,20,135,7⟩
  | 28 => ⟨77900,6044,3500,5670,5922,13,9,142,7⟩
  | 29 => ⟨81700,6466,3800,6044,6445,23,16,150,8⟩
  | 30 => ⟨85700,6910,4000,6466,6784,23,16,158,8⟩
  | 31 => ⟨90000,7404,4300,6910,7310,10,7,165,9⟩
  | _ => ⟨94600,7949,4600,7404,7836,27,19,172,10⟩

def prev (j : Fin 33) : Fin 33 := ⟨j.val-1,by omega⟩

theorem checks : ∀ j : Fin 33, let r := row j
    (r.h = 0 ∨ (row (prev j)).m + r.h = r.m ∧ (row (prev j)).H = r.l) ∧
    2^r.H*196609^r.h ≤ 2^(r.s+r.l+16*r.h) ∧
    0<r.b ∧ r.b≤r.a ∧ (r.a+r.b)^r.s*2^r.k ≤ 2^r.s*(r.a^r.h*r.b^(r.s-r.h)) ∧
    196609^r.h ≤ 2^(16*r.h+r.l) ∧
    55*1270000000*r.H + 24*1270000000000 + Frost.b r.i ≤ Frost.a r.i*r.m + r.k*1270000000000 :=
  by decide +kernel

theorem volume (j : Fin 33) :
    (rich (row j).h (row j).s).card*2^(row j).k ≤ 2^(row j).s :=
  sparsity (checks j).2.2.1 (checks j).2.2.2.1 (checks j).2.2.2.2.1

theorem margins (j : Fin 33) : let r := row j
    c*r.H + 24 ≤ β r.m + r.k := by
  let r := row j
  have hb : 55*1270000000*(r.H:ℝ) + 24*1270000000000 + Frost.b r.i ≤
      (Frost.a r.i:ℝ)*r.m + r.k*1270000000000 := by exact_mod_cast (checks j).2.2.2.2.2.2
  have hf := Frost.below r.m r.i
  unfold Frost.line at hf
  change c*r.H + 24 ≤ β r.m + r.k
  unfold c
  linarith only [hb,hf]

def M : ℕ := 94600

theorem last : 290052/1000 ≤ β M ∧ β M ≤ 290053/1000 := by
  constructor
  · refine le_trans ?_ (Frost.below M 10)
    rw [Frost.line,show Frost.a 10=6659544653 from rfl,show Frost.b 10=261626881796541 from rfl]
    norm_num [M]
  · have hs : ∀ i : Fin 13, Frost.a i*M ≤ Frost.b i + 290053*1270000000 := by decide +kernel
    have hu : (Frost.a (Frost.peak M):ℝ) * M ≤ Frost.b (Frost.peak M) + 290053*1270000000 :=
      by exact_mod_cast hs (Frost.peak M)
    unfold β Frost.line
    linarith only [hu]

theorem handoff {m : ℕ} {x : ℝ} (hm : m ≤ M) (h : D ≤ β m + g*x) :
    7904 ≤ x := by
  unfold g D at h
  linarith only [h,last.2,Frost.nondecreasing hm]

def Open (m y : ℕ) : Prop := ∀ j : Fin 33, m=(row j).m → 2^(row j).H ≤ y

theorem finish {m y : ℕ} (hm : m≤M) (hy : 0<y)
    (ho : Open m y) (hr : β m+g*bits y < D) : m < M := by
  refine lt_of_le_of_ne hm ?_
  intro hm'
  subst m
  have h : 2^7949 ≤ y := ho 32 rfl
  have he : e (bits y) ≤ e (7906:ℕ) := by
    apply e_mono
    unfold g D at hr
    push_cast
    linarith only [hr,last.1]
  rw [e_nat,e_bits hy] at he
  have hy' : y ≤ 2^7906 := by exact_mod_cast he
  exact (show (2:ℕ)^7906 < 2^7949 by decide).not_ge (h.trans hy')

open scoped Classical
noncomputable section
def penalty (r : Row) (x : ℕ) : ℝ :=
  if x<2^r.H ∧ Funded r.h r.s x then e (-β r.m)*(x:ℝ)^(c-1) else 0

theorem penalty_nn (r : Row) (x : ℕ) : 0≤penalty r x := by
  unfold penalty
  split
  · exact mul_nonneg (e_pos _).le (by positivity)
  · exact le_rfl

theorem invoice (j : Fin 33) :
    (∑ x ∈ range roof, penalty (row j) x) ≤ 20/2^24 := by
  unfold penalty
  rw [← sum_filter]
  exact stopping_fee (volume j) (margins j) (fun x hx => (mem_filter.mp hx).2)

def loss (x : ℕ) := ∑ j : Fin 33, penalty (row j) x
theorem loss_nn (x : ℕ) : 0 ≤ loss x := sum_nonneg fun _ _ => penalty_nn _ _

theorem loss_bound {μ : ℝ} (hμ : 0.000900≤μ) :
    (∑ x ∈ range roof, loss x) ≤ 20*μ/2^8 := by
  unfold loss
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => invoice j)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith only [hμ]

theorem pay {x : ℕ} (j : Fin 33) (hy : x<2^(row j).H)
    (hj : Funded (row j).h (row j).s x) :
    e (-β (row j).m)*(x:ℝ)^(c-1) ≤ loss x := by
  refine le_trans (b:=penalty (row j) x) ?_
    (single_le_sum (f:=fun i : Fin 33 => penalty (row i) x)
      (fun i _ => penalty_nn _ _) (mem_univ j))
  rw [penalty,ite_eq_left ⟨hy,hj⟩]

#print axioms checks
#print axioms volume
#print axioms margins
#print axioms finish
#print axioms loss_bound
#print axioms pay
end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Brook
end
