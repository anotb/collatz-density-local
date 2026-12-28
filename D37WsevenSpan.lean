module

public import D37WsevenQuarter

/-! Restrict the joint comparison to conductors 11 through 110.
Exterior counts are included at the individual primitive price. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Joint.Span
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five HeadRow ActiveEnergy Cascade
open Relax.Paid.Packet

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def Claim := Budget 11 110 4

def totals (a : Atom) (x : Pack.Row) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let z := totals a x j
    let v := single a x (a.l+j)
    if Inside 11 110 a.m a.n (a.l+j) then (z.1 + v^2,z.2) else (z.1,z.2+v)

def costs (a : Atom) (x : Pack.Row) := totals a x (a.r+1-a.l)

theorem values (a : Atom) (x : Pack.Row) :
    costs a x =
      (∑ d ∈ Icc a.l a.r with Inside 11 110 a.m a.n d, single a x d ^ 2,
       ∑ d ∈ Icc a.l a.r with ¬ Inside 11 110 a.m a.n d, single a x d) := by
  rw [costs,sum_filter,sum_filter,show Icc a.l a.r = Ico a.l (a.r+1) by
    ext i; rw [mem_Icc,mem_Ico]; omega,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
  generalize a.r+1-a.l = k
  induction k with
  | zero => simp [totals]
  | succ k ih =>
    rw [totals,ih,sum_range_succ,sum_range_succ]
    by_cases h : Inside 11 110 a.m a.n (a.l+k) <;> simp only [h,ite_true,
      ite_false,not_true_eq_false,not_false_eq_true,add_zero]

def checkRow (a : Atom) (x : Pack.Row) :=
  let v := costs a x
  decide (v.2 ≤ a.e ∧ 4*v.1 ≤ (a.e-v.2)^2 ∧ Relax.Paid.loss x.p a.l a.r ≤ a.b)

def Tested (a : Atom) : Prop := Shape a ∧ checkRow a (Pack.packed a.c a.H) = true

variable {D n : ℕ}

theorem combine {f g : ResidueGroup D → ℝ} {M N : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N)
    (h : energy f ≤ M^2) (k : energy g ≤ N^2) :
    energy (fun y => f y + g y) ≤ (M+N)^2 := by
  have hc : residueAvg D (fun y => f y * g y) ≤ M*N := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hm hn)
    rw [mul_pow]
    exact (weighted_cauchy f g).trans (mul_le_mul h k (energy_nonneg g) (sq_nonneg _))
  have he : (fun y => (f y+g y)^2) =
      fun y => f y^2 + g y^2 + (f y*g y + f y*g y) := by funext y; ring
  unfold energy at h k ⊢
  rw [he,residueAvg_add,residueAvg_add,residueAvg_add]
  linarith only [h,k,hc]

theorem Tested.energy_bound {a : Atom} (ha : Tested a) (h : Claim) (hd : a.n ≤ D) :
    energy (detail a.m a.n (refHead D (Renew.keep {[]} a.c a))) ≤
      ((a.e:ℝ) / 2^60)^2 := by
  obtain ⟨⟨hc,hm,ht,_,hr,hw⟩,hv⟩ := ha
  rw [checkRow,decide_eq_true_eq] at hv
  let x := Pack.packed a.c a.H
  let e := (costs a x).2
  have he : e ≤ a.e := hv.1
  have hmain : 4*(costs a x).1 ≤ (a.e-e)^2 := hv.2.1
  let T := Renew.keep {[]} a.c a
  have hT : T ⊆ safeHeads (2^a.c) a.H := fun _ hu =>
    Renew.live_subset _ _ _ (mem_filter.mp hu).1
  have hi : ∀ u ∈ T, ones u ∈ Icc a.l a.r := fun _ hu => (mem_filter.mp hu).2
  have hA : T ⊆ allWords a.H := fun _ hv' => mem_allWords.mpr (mem_safeHeads.mp (hT hv')).1
  let P := Inside 11 110 a.m a.n
  let A := T.filter (fun u => P (ones u))
  let B := T.filter (fun u => ¬ P (ones u))
  let J := (Icc a.l a.r).filter P
  let K := (Icc a.l a.r).filter (fun d => ¬ P d)
  have hAB : refHead D T = fun y => refHead D A y + refHead D B y := by
    funext y
    unfold refHead headLaw
    exact (sum_filter_add_sum_filter_not T (fun u => P (ones u)) _).symm
  have col (U : Finset BWord) (hU : U ⊆ T) (d : ℕ) (hmem : d ∈ Icc a.l a.r) :
      Relax.Paid.rate (a.m+1-d) * √(countMoment a.n a.H U d) ≤
        (single a x d : ℝ) / 2^60 := by
    have hp := Relax.Paid.energy_bound a.c a.H a.m a.n d d
    rw [Icc_self,sum_singleton] at hp
    have eq : Relax.Paid.energy a.c a.H a.m a.n d d = single a x d := by
      simp only [Relax.Paid.energy, Nat.add_sub_cancel_left,Relax.Paid.chargeTotal,
        Nat.add_zero,zero_add,single,x]
    rw [eq] at hp
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Pack.moment_le hc ht ((mem_Icc.mp hmem).2.trans hr) (hU.trans hT) a.n))
      (Relax.Paid.rate_nonneg _)).trans hp
  have hJ : ∀ d ∈ J, d ≤ a.m ∧ Inside 11 110 a.m a.n d := fun d hd =>
    ⟨((mem_Icc.mp (mem_filter.mp hd).1).2.trans hw),(mem_filter.mp hd).2⟩
  have hK : ∀ d ∈ K, d ≤ a.m := fun d hd =>
    (mem_Icc.mp (mem_filter.mp hd).1).2.trans hw
  have sj : ∀ w ∈ A, ones w ∈ J := fun w hw =>
    mem_filter.mpr ⟨hi _ (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  have sk : ∀ w ∈ B, ones w ∈ K := fun w hw =>
    mem_filter.mpr ⟨hi _ (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  have ha : A ⊆ T := filter_subset _ _
  have hb : B ⊆ T := filter_subset _ _
  have eJ : 4*(∑ d ∈ J,(single a x d : ℝ)^2) ≤ ((a.e-e : ℕ) : ℝ)^2 := by
    rw [values a x] at hmain
    change 4*(∑ d ∈ J,single a x d ^ 2) ≤ (a.e-e)^2 at hmain
    exact_mod_cast hmain
  have eK : ∑ d ∈ K,(single a x d : ℝ) = (e:ℝ) := by
    rw [← Nat.cast_sum]
    unfold e
    rw [values a x]
  have hcost : (((a.e-e : ℕ) : ℝ)/2^60+(e:ℝ)/2^60)^2 = ((a.e:ℝ)/2^60)^2 := by
    rw [← add_div,← Nat.cast_add,Nat.sub_add_cancel he]
  rw [← hcost,hAB,detail_add]
  refine combine (by positivity) (by positivity) ?_ ?_
  · have hs := Budget.squared h (by norm_num) (by decide) (by decide) hm hd
      (ha.trans hA) sj hJ
    have sq (d : ℕ) (hd : d ∈ J) :
        Relax.Paid.rate (a.m+1-d)^2 * countMoment a.n a.H A d ≤
          (single a x d : ℝ)^2 / (2^60)^2 := by
      have le_sqrt (u : ℝ) : u ≤ (√u)^2 := by
        rcases le_total 0 u with h|h
        · exact (Real.sq_sqrt h).symm.le
        exact h.trans (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left (le_sqrt _) (sq_nonneg _)).trans ?_
      rw [← mul_pow,← div_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Relax.Paid.rate_nonneg _) (Real.sqrt_nonneg _))
        (col A ha d (mem_filter.mp hd).1) _
    refine hs.trans ((mul_le_mul_of_nonneg_left (sum_le_sum sq) (by norm_num)).trans ?_)
    rw [← sum_div,← mul_div_assoc,div_pow]
    exact div_le_div_of_nonneg_right eJ (by positivity)
  · have hs := ref_head_energy hm hd (hb.trans hA) sk hK
      (fun d _ => Relax.Paid.rate_nonneg (a.m+1-d))
      (fun a' ha' _ d _ y hy => Relax.Paid.rate_upper shortProfile
        (by omega : a.m+1-d ≤ a'-d) y hy)
    refine hs.trans (pow_le_pow_left₀
      (sum_nonneg fun d _ => mul_nonneg (Relax.Paid.rate_nonneg _) (Real.sqrt_nonneg _)) ?_ _)
    refine (sum_le_sum fun d hd => col B hb d (mem_filter.mp hd).1).trans_eq ?_
    rw [← sum_div,eK]

theorem Tested.loss_bound {a : Atom} (ha : Tested a) (hd : a.H ≤ D) :
    residueAvg D (fun x => |law D a.c a.H x - refHead D (Renew.keep {[]} a.c a) x|) ≤
      (a.b:ℝ) / 2^48 := by
  obtain ⟨⟨hc,_,ht,hl,_,_⟩,hv⟩ := ha
  rw [checkRow,decide_eq_true_eq] at hv
  have ht' : (1:ℝ) < 2^a.c := one_lt_pow₀ (by norm_num) hc.ne'
  rw [law,Renew.layer_eq (Renew.root_front 0) (by simp) ht' hd]
  exact (Renew.keep_loss {[]} a.c a hd).trans ((Pack.omitted_le hc ht hl).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv.2.2) (by positivity)))


theorem segment (h : Claim) {a : Atom} (ha : Tested a) :
    Path a.c a.m a.n a.H a.H (a.e^2) a.b := by
  refine ⟨le_rfl,ha.1.2.1,?_⟩
  intro D m w k hh hd _ _ hk v hv hu
  let f := refHead D (Renew.keep {[]} a.c a)
  refine ⟨detail a.m a.n f,proj_detail_eq ha.1.2.1 le_rfl _,
    proj_detail_zero le_rfl ha.1.2.1 _,(ha.energy_bound h hd).trans_eq ?_,?_⟩
  · rw [normBill,Nat.cast_pow,div_pow]
    ring
  have hp (x : ResidueGroup D) :
      |detail a.m a.n (fun y => law D a.c a.H y * v y) x -
        v x * detail a.m a.n f x| ≤ |detail a.m a.n (fun y => law D a.c a.H y - f y) x| := by
    rw [detail_factor hk ha.1.2.1 hv, detail_sub,mul_comm (v x),← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu x)
  rw [sub_self,add_zero]
  refine (residueAvg_mono hp).trans ((residueAvg_abs_detail_le _ _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left (ha.loss_bound hh) (by norm_num)


theorem prepend (hc : Claim) {a : Atom} {U T E R : ℕ} (ha : Tested a)
    (h : Path a.c a.n n U T E R) (ht : a.H ≤ U) :
    Path a.c a.m n a.H T (a.e^2+E) (a.b+R) := by
  refine ⟨ht.trans h.1,ha.1.2.1.trans h.2.1,?_⟩
  intro D m w k hh hd hm hn hk v hv hu
  have hleft := (segment hc ha).2.2 D m w k (ht.trans (h.1.trans hh)) (h.2.1.trans hd)
    hm (h.2.1.trans hn) hk v hv hu
  have hright := (h.earlier ht).2.2 D m w k hh hd
    (hm.trans ha.1.2.1) hn (hk.trans ha.1.2.1) v hv hu
  have j := hleft.join ha.1.2.1 h.2.1 hright
  simpa only [normBill,massBill,Nat.cast_add,add_div,sub_self,add_zero,add_assoc] using j


#print axioms Tested.energy_bound
#print axioms Tested.loss_bound
#print axioms segment
#print axioms prepend

def group (t h i : ℕ) (x : Pack.Row) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let a := bead t (i+n)
    (decide (Shape a ∧ h ≤ a.H) && checkRow a (run 1 h x (a.H-h))) &&
      group t h i x n

def block (t h i k n : ℕ) (x y : Pack.Row) : Bool :=
  same (run 1 h x k) y && group t h i x n

structure Seen (t h i : ℕ) (x : Pack.Row) : Prop where
  state : Pack.packed 1 h = x
  rows : ∀ j < i, Tested (bead t j)

variable {t h i k j n : ℕ} {x y : Pack.Row}

private theorem run_result (h k : ℕ) :
    run 1 h (Pack.packed 1 h) k = Pack.packed 1 (h+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,ih,show h+(k+1) = h+k+1 by omega,Pack.packed]

private theorem same_result (h : same x y = true) : x = y := by
  cases x
  cases y
  simpa only [same,Bool.and_eq_true,decide_eq_true_eq,Pack.Row.mk.injEq] using h

private theorem read_group (hx : Pack.packed 1 h = x) (hg : group t h i x n = true)
    (hl : i ≤ j) (hr : j < i+n) : Tested (bead t j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [group] at hg
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
    rcases eq_or_ne j (i+n) with rfl|he
    · obtain ⟨⟨⟨hs,hb⟩,ha⟩,_⟩ := hg
      rw [← hx,run_result,Nat.add_sub_of_le hb] at ha
      exact ⟨hs,ha⟩
    exact ih hg.2 (by omega)

theorem Seen.start (t : ℕ) : Seen t 0 0 Pack.init :=
  ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Seen.step (hx : Seen t h i x) (hv : block t h i k n x y = true) :
    Seen t (h+k) (i+n) y := by
  rw [block,Bool.and_eq_true] at hv
  refine ⟨?_,fun j hj => ?_⟩
  · rw [← run_result,hx.state]
    exact same_result hv.1
  by_cases hj' : j < i
  · exact hx.rows j hj'
  exact read_group hx.state hv.2 (not_lt.mp hj') hj

#print axioms Seen.start
#print axioms Seen.step


end CollatzLocal.Narrow.DensityRoute.Port.Variation.Joint.Span
end
