module
public import D37ReweightCharge

/-! Separate exterior and central prices for each packet. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest.Reweight
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 35000



open CollatzLocal.Narrow.DensityRoute.Port.Variation.Joint
open ActiveEnergy Prefix HeadRow
open Cascade (bead normBill massBill)
open Relax.Paid.Packet (same)

def totals (a : Atom) (x : Pack.Row) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let z := totals a x j
    if Inside 11 80 a.m a.n (a.l+j) then 
      (z.1 + innerTerm a.m a.n a.H x (a.l+j)^2,z.2)
    else (z.1,z.2+single a.m a.n a.H x (a.l+j))

def costs (a : Atom) (x : Pack.Row) := totals a x (a.r+1-a.l)

theorem values (a : Atom) (x : Pack.Row) :
    costs a x =
      (∑ d ∈ Icc a.l a.r with Inside 11 80 a.m a.n d, innerTerm a.m a.n a.H x d ^ 2,
       ∑ d ∈ Icc a.l a.r with ¬ Inside 11 80 a.m a.n d, single a.m a.n a.H x d) := by
  rw [costs,sum_filter,sum_filter,show Icc a.l a.r = Ico a.l (a.r+1) by
    ext i; rw [mem_Icc,mem_Ico]; omega,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
  generalize a.r+1-a.l = k
  induction k with
  | zero => simp [totals]
  | succ k ih =>
    rw [totals,ih,sum_range_succ,sum_range_succ]
    by_cases h : Inside 11 80 a.m a.n (a.l+k) <;> simp only [h,ite_true,
      ite_false,not_true_eq_false,not_false_eq_true,add_zero]


def checkRow (a : Atom) (z : ℕ) (u v : Pack.Row) :=
  let x := costs a v
  decide (x.2 ≤ a.e ∧ x.1 ≤ z^2 ∧ Pack.omitted u.p a.l a.r ≤ a.b)


def Tested (a : Atom) (z : ℕ) : Prop := Frame a ∧ ∃ u v,
  Cert (fun _ => 1) 0 a.H u ∧ Cert (factor palette) 24 a.H v ∧ checkRow a z u v = true

def addOn (z g : ℕ) := z*g / 2^32 + 1
def priceOf (a : Atom) (z g : ℕ) := addOn z g + a.e
def Currency (Q : ℝ) (g : ℕ) : Prop := 0 ≤ Q ∧ Q * 2^64 ≤ (g : ℝ)^2

variable {g z D m n : ℕ} {Q : ℝ}
theorem Currency.cover (h : Currency Q g) (z : ℕ) : Q * (z:ℝ)^2 ≤ (addOn z g:ℝ)^2 := by
  have h₁ : (z:ℝ)*g ≤ 2^32 * (addOn z g:ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (z*g) (by decide : 0 < 2^32)).le
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ := mul_le_mul_of_nonneg_left h.2 (sq_nonneg (z:ℝ))
  linarith only [h₂,h₃]

theorem Tested.energy_bound {a : Atom} (ha : Tested a z) (h : Weighted Q) (hq : Currency Q g) (hd : a.n ≤ D) :
    energy (detail a.m a.n (W palette ((ha.1.1.trans ha.1.2.2.2.1).trans hd)
      (refHead D (keep a)))) ≤ ((priceOf a z g:ℝ) / 2^60)^2 := by
  obtain ⟨⟨h7,hz,_,hm,ht,_,hr,hw⟩,u,x,_,hc,hv⟩ := ha
  rw [checkRow,decide_eq_true_eq] at hv
  have he : (costs a x).2 ≤ a.e := hv.1
  have hmain : (costs a x).1 ≤ z^2 := hv.2.1
  let T := keep a
  have hT : T ⊆ live a.H := filter_subset _ _
  have hi : ∀ u ∈ T, ones u ∈ Icc a.l a.r := fun _ hu => (mem_filter.mp hu).2
  let P := Inside 11 80 a.m a.n
  let A := T.filter (fun u => P (ones u))
  let B := T.filter (fun u => ¬ P (ones u))
  let J := (Icc a.l a.r).filter P
  let K := (Icc a.l a.r).filter (fun d => ¬ P d)
  have hAB : W palette ((h7.trans hm).trans hd) (refHead D T) =
      fun y => W palette ((h7.trans hm).trans hd) (refHead D A) y +
        W palette ((h7.trans hm).trans hd) (refHead D B) y := by
    funext y
    unfold W refHead headLaw A B
    rw [← add_mul,sum_filter_add_sum_filter_not]
  have inRange (d : ℕ) (hd : d ∈ Icc a.l a.r) : 7 ≤ d ∧ d ≤ a.m ∧ d ≤ a.H :=
    ⟨hz.trans (mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans hw, (mem_Icc.mp hd).2.trans hr⟩
  have hJ : ∀ d ∈ J, d ≤ a.m ∧ Inside 11 80 a.m a.n d := fun d hj =>
    ⟨(inRange _ (mem_filter.mp hj).1).2.1,(mem_filter.mp hj).2⟩
  have sj : ∀ w ∈ A, ones w ∈ J := fun w hw =>
    mem_filter.mpr ⟨hi _ (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  have sk : ∀ w ∈ B, ones w ∈ K := fun w hw =>
    mem_filter.mpr ⟨hi _ (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  have ha : A ⊆ T := filter_subset _ _
  have hb : B ⊆ T := filter_subset _ _
  have eJ : Q*(∑ d ∈ J,(innerTerm a.m a.n a.H x d : ℝ)^2) ≤ (addOn z g : ℝ)^2 := by
    rw [values a x] at hmain
    change (∑ d ∈ J,innerTerm a.m a.n a.H x d ^ 2) ≤ z^2 at hmain
    refine (mul_le_mul_of_nonneg_left ?_ hq.1).trans (hq.cover z)
    exact_mod_cast hmain
  have eK : ∑ d ∈ K,(single a.m a.n a.H x d : ℝ) ≤ (a.e:ℝ) := by
    rw [← Nat.cast_sum]
    rw [values a x] at he
    exact Nat.cast_le.mpr he
  have hcost : ((addOn z g:ℝ)/2^60+(a.e:ℝ)/2^60)^2 =
      ((priceOf a z g:ℝ)/2^60)^2 := by
    rw [priceOf,Nat.cast_add,add_div]

  rw [← hcost,hAB,detail_add]
  refine combine (by positivity) (by positivity) ?_ ?_
  · have hs := split_bound sound safe h7 hm hd (ha.trans hT) sj
      (fun _ hj => inRange _ (mem_filter.mp hj).1) (priced h hJ) hq.1 hc ht
    refine hs.trans ?_
    simp only [div_pow,←sum_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right eJ (by positivity)
  · have hs := outside h7 hm hd (hb.trans hT) sk
      (fun _ hk => inRange _ (mem_filter.mp hk).1) hc ht
    rw [← sum_div] at hs
    exact hs.trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right eK (by positivity)) 2)

theorem Tested.loss_bound {a : Atom} (ha : Tested a z) (hd : a.H ≤ D) :
    residueAvg D (fun x => |law D a.H x - refHead D (keep a) x|) ≤
      (a.b:ℝ)/2^48 := by
  obtain ⟨⟨_,_,_,_,ht,hl,_,_⟩,u,v,hc,_,hv⟩ := ha
  rw [checkRow,decide_eq_true_eq] at hv
  have hc' (w : BWord) (hw : w ∈ live a.H) : ones w ≤ D :=
    (ones_le_length w).trans ((live_length hw).trans_le hd)
  rw [law,keep,Renew.subset_loss hc' (filter_subset _ _)]
  have he : bmass (live a.H) - bmass ((live a.H).filter (fun w => ones w ∈ Icc a.l a.r)) =
      bmass ((live a.H).filter (fun w => ones w ∉ Icc a.l a.r)) := by
    unfold bmass
    rw [← sum_filter_add_sum_filter_not (live a.H) (fun w => ones w ∈ Icc a.l a.r),
      add_sub_cancel_left]
  rw [he]
  exact (hc.omitted_le ht hl).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv.2.2) (by positivity))


private theorem undo {A : Finset BWord} (hk : 7 ≤ m) (hm : m ≤ n) (hd : n ≤ D)
    (hA : ∀ w ∈ A, 7 ≤ ones w)
    (T : ∀ d, ResidueGroup (D-d) → ℝ) (z : ℕ) :
    let u := fun x => rootWeight z (residueReduction ((hk.trans hm).trans hd) x)
    let v := fun x => reciprocal z (residueReduction ((hk.trans hm).trans hd) x)
    (fun y => v y * detail m n (fun x => headLaw D A T x * u x) y) =
      detail m n (headLaw D A T) := by
  intro u v
  have he (y : ResidueGroup D) :
      headLaw D A T y * u y * v y = headLaw D A T y := by
    by_cases hy : (residueReduction ((hk.trans hm).trans hd) y).val % 3 = 0
    · have hzero : headLaw D A T y = 0 := by
        refine sum_eq_zero fun w hw => ?_
        by_contra h
        rw [bT_support_low (hA w hw) ((hk.trans hm).trans hd) h] at hy
        have hh := supported (n:=7) (V:={w}) (H:=0) le_rfl
          (show 0 < ones w by have := hA w hw; omega) (headResidue 7 w)
          (by simpa only [residueReduction_self] using hy)
        simp [headDensity] at hh
      rw [hzero,zero_mul,zero_mul]
    · dsimp only [u,v]
      rw [mul_assoc,root_product _ _ hy,mul_one]
  have hv : proj 7 v = v := proj_of_lift ((hk.trans hm).trans hd) (reciprocal z)
  have e := detail_factor hk hm hv (fun x => headLaw D A T x * u x)
  rw [funext he] at e
  rw [e]
  funext y
  exact mul_comm _ _

theorem segment (hc : Weighted Q) (hq : Currency Q g) {a : Atom} (ha : Tested a z) :
    Path a.m a.n a.H a.H ((priceOf a z g)^2) a.b := by
  have hm := ha.1.2.2.2.1
  refine ⟨le_rfl,hm,?_⟩
  intro D m w hh hd _ _ h
  let f := refHead D (keep a)
  let g := W palette h f
  refine ⟨detail a.m a.n g,proj_detail_eq hm le_rfl _,proj_detail_zero le_rfl hm _,
    (ha.energy_bound hc hq hd).trans_eq ?_,?_⟩
  · rw [normBill,Nat.cast_pow,div_pow]
    ring
  have hu (w : BWord) (hw : w ∈ keep a) : 7 ≤ ones w :=
    ha.1.2.1.trans (mem_Icc.mp (mem_filter.mp hw).2).1
  have he : (fun y => low palette h y * detail a.m a.n g y) = detail a.m a.n f :=
    undo ha.1.1 hm hd hu (fun d => refDensity (D-d)) palette
  have hp (x : ResidueGroup D) :
      |detail a.m a.n (law D a.H) x - low palette h x * detail a.m a.n g x| =
      |detail a.m a.n (fun y => law D a.H y - f y) x| := by
    rw [detail_sub]
    exact congrArg (fun y => |detail a.m a.n (law D a.H) x - y|) (congrFun he x)
  simp only [hp,sub_self,add_zero]
  exact (residueAvg_abs_detail_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (ha.loss_bound hh) (by norm_num))


theorem prepend (hc : Weighted Q) (hq : Currency Q g) {a : Atom} {U T E R : ℕ} (ha : Tested a z)
    (h : Path a.n n U T E R) (ht : a.H ≤ U) :
    Path a.m n a.H T ((priceOf a z g)^2+E) (a.b+R) := by
  have hm := ha.1.2.2.2.1
  refine ⟨ht.trans h.1,hm.trans h.2.1,?_⟩
  intro D m w hh hd hs hn hk
  have hleft := (segment hc hq ha).2.2 D m w (ht.trans (h.1.trans hh)) (h.2.1.trans hd)
    hs (h.2.1.trans hn) hk
  have hright := (h.earlier ht).2.2 D m w hh hd (hs.trans hm) hn hk
  have j := hleft.join hm h.2.1 hright
  simpa only [normBill,massBill,Nat.cast_add,add_div,sub_self,add_zero,add_assoc] using j


#print axioms Tested.energy_bound
#print axioms prepend

def index (b j : ℕ) := (b >>> (64*j)) % 2^64

def group (b t h i : ℕ) (x y : Pack.Row) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let a := bead t (i+n)
    (decide (Frame a ∧ h ≤ a.H) &&
      checkRow a (index b (i+n)) (roll h x (a.H-h)) (roll h y (a.H-h))) &&
      group b t h i x y n

def block (b t h i k n : ℕ) (x y u v : Pack.Row) : Bool :=
  ((same (roll h x k) u && same (roll h y k) v) && decide (h+k ≤ 10000)) &&
    group b t h i x y n

structure Seen (b t h i : ℕ) (x y : Pack.Row) : Prop where
  state : Cert (fun _ => 1) 0 h x
  weighted : Cert (factor palette) 24 h y
  rows : ∀ j < i, Tested (bead t j) (index b j)

variable {b t h i k j : ℕ} {x y u v : Pack.Row}

private theorem same_result (h : same x y = true) : x = y := by
  cases x
  cases y
  simpa only [same,Bool.and_eq_true,decide_eq_true_eq,Pack.Row.mk.injEq] using h

private theorem read_group (hx : Seen b t h i x y) (hg : group b t h i x y n = true)
    (hl : i ≤ j) (hr : j < i+n) : Tested (bead t j) (index b j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [group] at hg
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
    rcases eq_or_ne j (i+n) with rfl|he
    · obtain ⟨⟨⟨hs,hb⟩,ha⟩,_⟩ := hg
      have hm : (bead t (i+n)).H ≤ 10000 := hs.2.2.2.2.1
      have hb' := Nat.add_sub_of_le hb
      have hm' := hb'.trans_le hm
      have h1 := hx.state.roll unit_weight hm'
      have h2 := hx.weighted.roll (has_weight sound) hm'
      rw [hb'] at h1 h2
      exact ⟨hs,_,_,h1,h2,ha⟩
    exact ih hg.2 (by omega)

theorem Seen.start (b t : ℕ) : Seen b t 24 0 (roll 0 Pack.init 24) initialRow :=
  ⟨Crest.start.roll unit_weight (by decide : 0+24 ≤ 10000),launched,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Seen.step (hx : Seen b t h i x y) (hv : block b t h i k n x y u v = true) :
    Seen b t (h+k) (i+n) u v := by
  simp only [block,Bool.and_eq_true,decide_eq_true_eq] at hv
  rw [← same_result hv.1.1.1,← same_result hv.1.1.2]
  refine ⟨hx.state.roll unit_weight hv.1.2,hx.weighted.roll (has_weight sound) hv.1.2,?_⟩
  intro j hj
  by_cases hj' : j < i
  · exact hx.rows j hj'
  exact read_group hx hv.2 (not_lt.mp hj') hj


#print axioms Seen.start
#print axioms Seen.step

end CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest.Reweight
end
