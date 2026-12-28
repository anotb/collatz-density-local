module
public import D37RebillPacket

/-! Charge first count failures exactly once, regardless of the number of precision changes. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 35000


open ActiveEnergy Prefix HeadRow
open Cascade (one_hit normBill massBill)
noncomputable section
variable {D m n k w s L H E R Z : ℕ}

def debit (m w t : ℕ) :=
  ∑ u ∈ lost t, ((2:ℝ)^u.length)⁻¹ * Cascade.fee m w (ones u)
def hits (m w H : ℕ) := ∑ t ∈ range H, debit m w t

theorem hits_mono (m w : ℕ) : Monotone (hits m w) := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h)
    fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (Cascade.fee_nonneg _ _ _)

theorem step_difference {t : ℕ} (ht : t+1 ≤ D) (y : ResidueGroup D) :
    law D t y - law D (t+1) y = ∑ u ∈ lost t, Renew.part D {[]} u y := by
  have h (u : BWord) : Renew.part D {[]} u y =
      bT D (D-ones u) u (refDensity (D-ones u)) y := by
    rw [Renew.part,show Renew.future {[]} u = {[]} by simp [Renew.future],Renew.root_ref]
  have hc : refHead D (more t) = refHead D (live t) := Renew.refHead_complete
    (bPrefixFree_of_length (fun _ hu => live_length hu))
    (fun _ hu => (live_length hu).le.trans (Nat.le_succ _)) ht
  have hv : live (t+1) = (more t).filter (fun u => ones u < edge (t+1)) := by
    rw [live,more]
  rw [law,law,← hc,hv, sub_eq_iff_eq_add']
  unfold refHead headLaw lost
  simp only [h]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem paid_change (hm : m ≤ s) (hs : s ≤ n) (hn : n ≤ m+w) (hd : n ≤ D)
    (ht : L ≤ H) (hh : H ≤ D) :
    projectionVariation s n (fun y => law D L y - law D H y) ≤
      hits m w H - hits m w L := by
  induction H, ht using Nat.le_induction with
  | base => simp [projectionVariation,detail]
  | succ t ht ih =>
    have he (y : ResidueGroup D) :
        law D L y - law D (t+1) y = law D L y - law D t y +
          ∑ u ∈ lost t, Renew.part D {[]} u y := by
      rw [← step_difference hh]
      ring
    simp only [he]
    refine (Renew.variation_add s n _ _).trans ?_
    have hj := ih (by omega)
    rw [hits,sum_range_succ,add_sub_right_comm]
    exact add_le_add hj ((Renew.variation_sum _ _ _ (Renew.part D {[]})).trans
      (sum_le_sum fun u hu => one_hit hm hs hn hd u
        ((ones_le_length u).trans ((lost_length hu).trans_le hh))))

def Path (s n L H E R : ℕ) : Prop :=
  L ≤ H ∧ s ≤ n ∧ ∀ (D m w : ℕ), H ≤ D → n ≤ D → m ≤ s → n ≤ m+w → ∀ h : 7 ≤ D,
    Band (low palette h) s n (law D L)
      (normBill E) (massBill R + (hits m w H - hits m w L))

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

theorem segment (hc : Claim) {a : Atom} (ha : Tested a) :
    Path a.m a.n a.H a.H (a.e^2) a.b := by
  have hm := ha.1.2.2.2.1
  refine ⟨le_rfl,hm,?_⟩
  intro D m w hh hd _ _ h
  let f := refHead D (keep a)
  let g := W palette h f
  refine ⟨detail a.m a.n g,proj_detail_eq hm le_rfl _,proj_detail_zero le_rfl hm _,
    (ha.energy_bound hc hd).trans_eq ?_,?_⟩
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

theorem Path.earlier {A E R : ℕ} (h : Path s n L H E R) (hl : A ≤ L) :
    Path s n A H E R := by
  refine ⟨hl.trans h.1,h.2.1,?_⟩
  intro D m w hh hd hm hn hk
  let v := low palette hk
  obtain ⟨g,hg,hz,he,hr⟩ := h.2.2 D m w hh hd hm hn hk
  refine ⟨g,hg,hz,he,?_⟩
  have hp (x : ResidueGroup D) :
      |detail s n (law D A) x - v x * g x| ≤
      |detail s n (fun y => law D A y - law D L y) x| +
      |detail s n (law D L) x - v x * g x| := by
    rw [detail_sub]
    exact abs_sub_le _ _ _
  have hpay := paid_change hm h.2.1 hn hd hl (h.1.trans hh)
  rw [projectionVariation,div_le_iff₀ (by norm_num : (0:ℝ) < 2)] at hpay
  refine (residueAvg_mono hp).trans ((residueAvg_add _ _).trans_le ((add_le_add hpay hr).trans_eq ?_))
  ring

theorem prepend (hc : Claim) {a : Atom} {U T E R : ℕ} (ha : Tested a)
    (h : Path a.n n U T E R) (ht : a.H ≤ U) :
    Path a.m n a.H T (a.e^2+E) (a.b+R) := by
  have hm := ha.1.2.2.2.1
  refine ⟨ht.trans h.1,hm.trans h.2.1,?_⟩
  intro D m w hh hd hs hn hk
  have hleft := (segment hc ha).2.2 D m w (ht.trans (h.1.trans hh)) (h.2.1.trans hd)
    hs (h.2.1.trans hn) hk
  have hright := (h.earlier ht).2.2 D m w hh hd (hs.trans hm) hn hk
  have j := hleft.join hm h.2.1 hright
  simpa only [normBill,massBill,Nat.cast_add,add_div,sub_self,add_zero,add_assoc] using j

#print axioms step_difference
#print axioms paid_change
#print axioms segment
#print axioms prepend

end

end CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 35000


open Prefix
open Cascade (normBill massBill digit digit_eq sumAt sumAt_eq)
variable {m w H L E R Z : ℕ}

def rootOK (E z : ℕ) := E ≤ z^2 * (6*2^24)
instance (E z : ℕ) : Decidable (rootOK E z) := by unfold rootOK; infer_instance

theorem norm_cost (hk : 7 ≤ m) (path : Path m (m+w) L H E R) (hz : rootOK E Z) :
    V (m+w) w ≤ massBill Z + massBill R + hits m w H := by
  let D := max (m+w) H
  have hn : m+w ≤ D := le_max_left _ _
  have hh : H ≤ D := le_max_right _ _
  have ht := hk.trans (path.2.1.trans hn)
  have ha := (path.earlier (Nat.zero_le _)).2.2 D m w hh hn le_rfl le_rfl ht
  have ht' : law D 0 = refDensity D := by rw [law,live,Renew.root_ref]
  have hh' : hits m w 0 = 0 := by simp [hits]
  have hb := ha.bound (lifted_fee_energy safe ht)
  rw [ht',hh',sub_zero,ambient_eq path.2.1 hn,Nat.add_sub_cancel_left] at hb
  rw [add_assoc]
  refine hb.trans (add_le_add ?_ le_rfl)
  have hs : (E : ℝ) ≤ (Z:ℝ)^2 * (6*2^24) := by
    unfold rootOK at hz
    exact_mod_cast hz
  rw [normBill,massBill]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [div_pow]
  linarith only [hs]

theorem count_hits {J : ℕ} {x : Pack.Row} (hc : Cert (fun _ => 1) 0 J x)
    (hh : H ≤ J) (hj : J ≤ 10000) (m w : ℕ) :
    hits m w H ≤ ∑ i ∈ range (J+1),
      (digit x.t i : ℝ) / 2^48 * Cascade.fee m w i := by
  have hstep (j : ℕ) (hj' : j ∈ range J) :
      debit m w j = ∑ i ∈ range (J+1), hit (fun _ => 1) j i * Cascade.fee m w i := by
    have hi (u : BWord) (hu : u ∈ lost j) : ones u ∈ range (J+1) := by
      have hl := lost_length hu
      have := mem_range.mp hj'
      exact mem_range.mpr (Nat.lt_succ_of_le ((ones_le_length u).trans (by omega)))
    rw [debit,← sum_fiberwise_of_maps_to (g:=ones) hi]
    refine sum_congr rfl fun i _ => ?_
    rw [hit,sum_div,sum_mul]
    exact sum_congr rfl fun u hu => by
      rw [(mem_filter.mp hu).2,lost_length (mem_filter.mp hu).1,one_div]
  refine (hits_mono m w hh).trans ?_
  rw [hits,sum_congr rfl hstep,sum_comm]
  refine sum_le_sum fun i hi => ?_
  have hle := (hc.bound hj (Nat.le_of_lt_succ (mem_range.mp hi))).2.2.2
  have he : (Pack.scale:ℝ) = 2^48 := by norm_num [Pack.scale]
  rw [digit_eq,← sum_mul]
  refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr ?_) (Cascade.fee_nonneg _ _ _)
  rw [visits,Nat.Ico_zero_eq_range,he] at hle
  exact hle

def due (X m K R Z : ℕ) (P : ℕ → ℕ) :=
  (R+Z+Cascade.residual X K)*2^48 + sumAt (fun d => digit X d * P (m-d)) K

theorem hit_bound {J K X : ℕ} {x : Pack.Row} (hc : Cert (fun _ => 1) 0 J x) (hh : H ≤ J) (hj : J ≤ 10000)
    (he : x.t = X) (hclean : Relax.Account.Clean X (J+1))
    (hk : K ≤ J) (hm : K < m) (P : ℕ → ℕ)
    (hp : ∀ i, 1 ≤ i → i ≤ K → V (m-i+w) w ≤ massBill (P (m-i))) :
    hits m w H ≤
      ((sumAt (fun d => digit X d * P (m-d)) K:ℕ) : ℝ) / 2^96 + massBill (Cascade.residual X K) := by
  refine (count_hits hc hh hj m w).trans ?_
  rw [he,← sum_range_add_sum_Ico _ (by omega : K+1 ≤ J+1)]
  refine add_le_add ?_ ?_
  · have h0 : digit X 0 = 0 := by rw [digit_eq,Batch.digit,pow_zero,Nat.div_one,hclean.2.1]
    rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ K+1),sum_range_one,h0,
      Nat.cast_zero,zero_div,zero_mul,zero_add,sumAt_eq,Nat.cast_sum,sum_div]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    rw [Cascade.fee,ite_eq_right (show ¬ m ≤ i by omega)]
    refine (mul_le_mul_of_nonneg_left (hp i ha (by omega)) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul,massBill]
    ring
  · have hu (i : ℕ) : Cascade.fee m w i ≤ 1 := by
      rw [Cascade.fee]
      split
      · exact le_rfl
      exact V_le_one _ _
    refine le_trans (sum_le_sum fun i _ =>
      mul_le_of_le_one_right (by positivity : 0 ≤ (digit X i : ℝ)/2^48) (hu i)) ?_
    rw [← sum_div,massBill,Cascade.residual,Relax.Account.tail_eq hclean,← sum_filter,
      show (range (J+1)).filter (fun d => K+1 ≤ d) = Ico (K+1) (J+1) by
        ext i; simp only [mem_filter,mem_range,mem_Ico,and_comm], Nat.cast_sum]
    simp only [digit_eq,le_refl]


theorem grant {J K X : ℕ} {x : Pack.Row} (hc : Cert (fun _ => 1) 0 J x)
    (hh : H ≤ J) (hj : J ≤ 10000)
    (he : x.t = X) (hclean : Relax.Account.Clean X (J+1))
    (hk : K ≤ J) (hm : K < m) (h7 : 7 ≤ m) (P : ℕ → ℕ)
    (hp : ∀ i, 1 ≤ i → i ≤ K → V (m-i+w) w ≤ massBill (P (m-i)))
    (path : Path m (m+w) L H E R) (hz : rootOK E Z) {B : ℕ}
    (hbill : due X m K R Z P ≤ B * 2^48) :
    V (m+w) w ≤ massBill B := by
  have hs := norm_cost h7 path hz
  have ht := hit_bound hc hh hj he hclean hk hm P hp
  refine hs.trans ((add_le_add le_rfl ht).trans ?_)
  have h : ((R:ℝ) + Z + Cascade.residual X K) * 2^48 +
      ((sumAt (fun d => digit X d * P (m-d)) K : ℕ) : ℝ) ≤ (B:ℝ) * 2^48 := by
    unfold due at hbill
    exact_mod_cast hbill
  unfold massBill
  linarith only [h]

#print axioms norm_cost
#print axioms count_hits
#print axioms hit_bound
#print axioms grant


end CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
end

