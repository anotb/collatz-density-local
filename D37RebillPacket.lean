module
public import D37RebillTwin
public import D37RebillStock

/-! The interior uses a simultaneous branch, the exterior is billed at
the individual primitive price. All counts are weighted at the same root. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 35000


open CollatzLocal.Narrow.DensityRoute.Port.Variation.Joint
open ActiveEnergy Prefix

def Claim : Prop := Budget 11 80 4
def totals (a : Atom) (x : Pack.Row) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let z := totals a x j
    let v := single a.m a.n a.H x (a.l+j)
    if Inside 11 80 a.m a.n (a.l+j) then (z.1 + v^2,z.2) else (z.1,z.2+v)

def costs (a : Atom) (x : Pack.Row) := totals a x (a.r+1-a.l)

theorem values (a : Atom) (x : Pack.Row) :
    costs a x =
      (∑ d ∈ Icc a.l a.r with Inside 11 80 a.m a.n d, single a.m a.n a.H x d ^ 2,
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


def checkRow (a : Atom) (u v : Pack.Row) :=
  let x := costs a v
  decide (x.2 ≤ a.e ∧ 4*x.1 ≤ (a.e-x.2)^2 ∧ Pack.omitted u.p a.l a.r ≤ a.b)

def Frame (a : Atom) : Prop := 7 ≤ a.m ∧ 7 ≤ a.l ∧ Cascade.Shape a
instance (a : Atom) : Decidable (Frame a) := by unfold Frame; infer_instance

def Tested (a : Atom) : Prop := Frame a ∧ ∃ u v,
  Cert (fun _ => 1) 0 a.H u ∧ Cert (factor palette) 24 a.H v ∧ checkRow a u v = true

def keep (a : Atom) := (live a.H).filter (fun u => ones u ∈ Icc a.l a.r)
noncomputable def law (D H : ℕ) := refHead D (live H)

variable {D m n H : ℕ} {A : Finset BWord} {x : Pack.Row}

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


theorem outside (h7 : 7 ≤ m) (hm : m ≤ n) (hn : n ≤ D) (hA : A ⊆ live H)
    {K : Finset ℕ} (ha : ∀ w ∈ A, ones w ∈ K)
    (hd : ∀ d ∈ K, 7 ≤ d ∧ d ≤ m ∧ d ≤ H)
    (hc : Cert (factor palette) 24 H x) (ht : H ≤ 10000) :
    energy (detail m n (W palette ((h7.trans hm).trans hn) (refHead D A))) ≤
      (∑ d ∈ K, (single m n H x d : ℝ)/2^60)^2 := by
  induction K using Finset.induction_on generalizing A with
  | empty =>
    have he : A = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => notMem_empty _ (ha u hu)
    rw [he]
    unfold W refHead headLaw
    simp [energy,detail]
  | @insert d K hk ih =>
    let S := A.filter (fun u => ones u = d)
    let T := A.filter (fun u => ¬ones u = d)
    have hS : ∀ u ∈ S, ones u ∈ ({d} : Finset ℕ) :=
      fun _ hu => mem_singleton.mpr (mem_filter.mp hu).2
    have hT : ∀ u ∈ T, ones u ∈ K := fun u hu =>
      (mem_insert.mp (ha u (mem_filter.mp hu).1)).resolve_left (mem_filter.mp hu).2
    have h₀ := hd d (mem_insert_self _ _)
    have hs := split_bound sound safe h7 hm hn ((filter_subset _ A).trans hA) hS
      (fun j hj => (mem_singleton.mp hj).symm ▸ h₀)
      (price_single h₀.2.1) zero_le_one hc ht
    rw [sum_singleton,one_mul] at hs
    have ht' := ih ((filter_subset _ A).trans hA) hT
      (fun j hj => hd j (mem_insert_of_mem hj))
    have he : W palette ((h7.trans hm).trans hn) (refHead D A) =
        fun y => W palette ((h7.trans hm).trans hn) (refHead D S) y +
          W palette ((h7.trans hm).trans hn) (refHead D T) y := by
      funext y
      unfold W refHead headLaw S T
      rw [← add_mul,sum_filter_add_sum_filter_not]
    rw [he,detail_add,sum_insert hk]
    exact combine (by positivity) (sum_nonneg fun _ _ => by positivity) hs ht'

theorem Tested.energy_bound {a : Atom} (ha : Tested a) (h : Claim) (hd : a.n ≤ D) :
    energy (detail a.m a.n (W palette ((ha.1.1.trans ha.1.2.2.2.1).trans hd)
      (refHead D (keep a)))) ≤ ((a.e:ℝ) / 2^60)^2 := by
  obtain ⟨⟨h7,hz,_,hm,ht,_,hr,hw⟩,u,x,_,hc,hv⟩ := ha
  rw [checkRow,decide_eq_true_eq] at hv
  let e := (costs a x).2
  have he : e ≤ a.e := hv.1
  have hmain : 4*(costs a x).1 ≤ (a.e-e)^2 := hv.2.1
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
  have eJ : 4*(∑ d ∈ J,(single a.m a.n a.H x d : ℝ)^2) ≤ ((a.e-e : ℕ) : ℝ)^2 := by
    rw [values a x] at hmain
    change 4*(∑ d ∈ J,single a.m a.n a.H x d ^ 2) ≤ (a.e-e)^2 at hmain
    exact_mod_cast hmain
  have eK : ∑ d ∈ K,(single a.m a.n a.H x d : ℝ) = (e:ℝ) := by
    rw [← Nat.cast_sum]
    unfold e
    rw [values a x]
  have hcost : (((a.e-e : ℕ) : ℝ)/2^60+(e:ℝ)/2^60)^2 = ((a.e:ℝ)/2^60)^2 := by
    rw [← add_div,← Nat.cast_add,Nat.sub_add_cancel he]

  rw [← hcost,hAB,detail_add]
  refine combine (by positivity) (by positivity) ?_ ?_
  · have hs := split_bound sound safe h7 hm hd (ha.trans hT) sj
      (fun _ hj => inRange _ (mem_filter.mp hj).1) (price_main h hJ) (by norm_num) hc ht
    refine hs.trans ?_
    simp only [div_pow,←sum_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right eJ (by positivity)
  · have hs := outside h7 hm hd (hb.trans hT) sk
      (fun _ hk => inRange _ (mem_filter.mp hk).1) hc ht
    rwa [← sum_div,eK] at hs

theorem Tested.loss_bound {a : Atom} (ha : Tested a) (hd : a.H ≤ D) :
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

#print axioms outside
#print axioms Tested.energy_bound
#print axioms Tested.loss_bound


end CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
end

