module

public import D37RestartClock
public import NearVisit
import all BookingIntegration
import all ClockMark
import all ClockFinish

/-! Booking after the date 25 restart. The weight can stop at every
    permissible odd prefix, starting before the first new block. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock

open Finset CollatzPosDens.Level.FixedTime Five Fourth Restart
open CollatzPosDens hiding scale
open Active hiding Seed family Weighted Decreasing Inherited B hist M drops booked total mark clock family_prefix
    family_shape family_head family_sum family_sum_add extendWeight_eq extendWeight_weighted
    extendWeight_inherited inherited_decreasing mem_family weight_tails family_offset one_weighted
    one_inherited B_nonneg M_nonneg drops_nonneg drops_zero booked_nonneg M_le_total total_of_inherited
    descendants_le delay delay_total through_date M_next total_diff hist_nonneg hist_pair hist_pair_sum
    B_hist row_spaced hist_cap M_hist M_next_hist mark_hist booked_zero reset_upper reset_central
    late_input clock_proj mark_as_branches mark_next_le mark_complement clock_next_le mark_window
    clock_scaled
open Fourth.Book (stopped Alive failed_prefix hits level level_eq hits_credit test
  lastWindow last_mem last_card lastCharge level_low level_high)
open Fourth.Wide (Receipt grid_data reachable charge bill)
open Fourth.JointClock (Design finalMark final_test row bill_bound receipt_visit le_wide)

set_option exponentiation.threshold 200000
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {A U : Finset BWord} {α β : BWord → ℝ} {N t i j D h q K S b : ℕ} {u v w : BWord}
  {f : ResidueGroup D → ℝ} {I : Finset ℕ} {ξ : ℝ} {c : Design}

theorem stopped_seed (hA : Seed A) (hL : 14607 ≤ crossingLevel N t)
    (α : BWord → ℝ) (u : BWord) (hu : u ∈ A) : stopped A α N t u = α u := by
  have ha : Alive N t u := by
    intro w hp _ _
    obtain ⟨_, hx⟩ := hA
    have hs := (hx u hu).2.2.1
    rw [span_start, mem_Icc] at hs
    have hl : (w.length : ℝ) ≤ 14606 := by
      exact_mod_cast hp.length_le.trans hs.2
    rw [Yv]
    have h3 : 0 ≤ L3 := by linarith only [L3_gt]
    linarith only [hl,hL,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (ones w)) h3]
  rw [stopped, ite_eq_left ha, extendWeight_eq hA α hu (List.prefix_refl _)]

theorem stopped_weighted (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (N t : ℕ) : Weighted A (stopped A α N t) := by
  intro j hj u hu
  rw [stopped]
  split
  · exact extendWeight_weighted hA hα j hj u hu
  exact ⟨le_rfl,zero_le_one⟩

theorem stopped_decreasing (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (N t : ℕ) : Decreasing A (stopped A α N t) := by
  intro j hj u hu v hv
  by_cases h : Alive N t (u ++ v)
  · rw [stopped, ite_eq_left h, stopped, ite_eq_left (h.prefix (List.prefix_append _ _)),
      extendWeight_inherited hA α j hj u hu v hv]
  rw [stopped, ite_eq_right h]
  exact (stopped_weighted hA hα N t j hj.le u hu).1

theorem dropped (hA : Seed A) (hj : j < 256) (hu : u ∈ family A j)
    (hv : v ∈ block j u.length) (hd : stopped A α N t (u ++ v) ≠ stopped A α N t u) :
    Alive N t u ∧ ¬ Alive N t (u ++ v) := by
  constructor
  · by_contra bad
    have hn : ¬ Alive N t (u ++ v) := fun h => bad (h.prefix (List.prefix_append _ _))
    exact hd (by rw [stopped, ite_eq_right hn, stopped, ite_eq_right bad])
  intro he
  apply hd
  rw [stopped, ite_eq_left he, stopped, ite_eq_left (he.prefix (List.prefix_append _ _)),
    extendWeight_inherited hA α j hj u hu v hv]

theorem integrate (hA : Seed A) (ht : 1 ≤ t) (hj : j < 256)
    (hsub : U ⊆ family A j) {I : Finset ℕ} (hI : ∀ u ∈ U, u.length ∈ I)
    (hw : I ⊆ window j) {F : ℕ → Finset BWord} (hp : ∀ S, BPrefixFree (F S))
    (hc : ∀ S, ∀ w ∈ F S, ones w ≤ q) (hq : q ≤ D) (hu : q ≤ nextQ j)
    (hf : ∀ y, 0 ≤ f y) :
    Active.scale * ∑ u ∈ U, ∑ w ∈ F u.length, test t (q - ones w) f (u ++ w) ≤
      (0.376 * I.card) * residueAvg D f := by
  rw [← sum_fiberwise_of_maps_to (s := U) (t := I) (g := List.length) hI,
      mul_sum, mul_comm (0.376 : ℝ), mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun S hS => ?_
  have hs : Spaced q (0.376 / Active.scale) t (U.filter fun u => u.length = S) := by
    intro g
    refine le_trans ?_ (row_spaced hA ht hj hu (hw hS) g)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ =>
      mul_nonneg (rawTerm_nonneg _ _) (abs_nonneg _))
    exact filter_subset_filter _ hsub
  have he (u : BWord) (hm : u ∈ U.filter fun v => v.length = S) :
      (∑ w ∈ F u.length, test t (q - ones w) f (u ++ w)) =
        ∑ w ∈ F S, test t (q - ones w) f (u ++ w) := by
    rw [(mem_filter.mp hm).2]
  rw [sum_congr rfl he]
  exact Book.slice (hp S) (hc S) hq hf hs

private theorem off (hA : Seed A) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4) (hj : j < 253) (h25 : j ≠ 25) (hu : u ∈ family A j)
    (hw : ones w ≤ nextQ j) : (boff (u ++ w) : ℝ) ≤ 63 / 64 := by
  obtain ⟨ho,_,hs⟩ := family_shape_old hA (by omega) hu h25
  have hb : (boff w : ℝ) ≤ 3 ^ ones w :=
    ((boff_count_bound w).trans (sub_le_self _ zero_le_one)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hp : (bwt u : ℝ) * (boff w : ℝ) ≤ 1 / 2 ^ 77 := by
    refine (mul_le_mul_of_nonneg_left hb (Rat.cast_nonneg.mpr (bwt_pos _).le)).trans ?_
    rw [mul_comm, bwt, ho]
    push_cast
    rw [← mul_div_assoc, ← pow_add]
    exact packing (by omega) hw hs
  rw [boff_append, Rat.cast_add, Rat.cast_mul]
  linarith only [hp,(family_offset ha (by omega) hu).2,hxi]

open Classical in
theorem stage (hA : Seed A) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4) (ht : 1 ≤ t) (hj : j < 253) (h25 : j ≠ 25) (hh : h ≤ q)
    (hq : q ≤ nextQ j) (hk : d j + h ≤ Wide.horizon N t) (hI : I ⊆ window j)
    {f : BWord → ℝ}
    (hf : ∀ u ∈ family A j, f u ≤ if Alive N t u ∧ u.length ∈ I then
      scale * (∑ w ∈ hits N t j D h q u.length, Mid.credit t (q - ones w) (u ++ w)) else 0) :
    Receipt 80000000 N t (d j) (d j + h) (∑ u ∈ family A j, f u) (0.376 * I.card) := by
  let U := (family A j).filter fun u => Alive N t u ∧ u.length ∈ I
  let F := hits N t j D h q
  let P := U.biUnion fun u => (F u.length).image fun w => u ++ w
  let m (w : BWord) := d j + q - ones w
  have hd : q ≤ 80000000 := hq.trans (grid_data hj).1
  have hs : U ⊆ family A j := filter_subset _ _
  have hp : BPrefixFree U := fun a ha b hb => family_prefix hA (by omega) a (hs ha) b (hs hb)
  have hm (u : BWord) (hu : u ∈ U) (w : BWord) : m (u ++ w) = q - ones w := by
    simp only [m,ones_append,(family_shape hA (by omega) (hs hu)).1]
    omega
  have hc (S : ℕ) (w : BWord) (hw : w ∈ F S) :=
    (Mid.mem_tips.mp hw).2.2.1.trans hh
  have he (g : ℕ → BWord → ℝ) :
      (∑ v ∈ P, g (m v) v) =
        ∑ u ∈ U, ∑ w ∈ F u.length, g (q - ones w) (u ++ w) := by
    unfold P
    rw [seed_prefix_sum hp]
    exact sum_congr rfl fun u hu => sum_congr rfl fun w _ => by rw [hm u hu w]
  refine ⟨P,m,?_,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,im⟩ := mem_biUnion.mp hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp im
    obtain ⟨_,hfp,hcount,_⟩ := Mid.mem_tips.mp hw
    obtain ⟨ho,hl,_⟩ := family_shape hA (by omega) (hs hu)
    rw [level_eq N t ho] at hfp
    have hn : 0 < ones w := by
      obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp hfp.1
      rw [ones_append, show ones [true] = 1 by rfl]
      omega
    have hd₀ : 2044 ≤ ones u := by
      rw [ho, ← start_dates.1]
      exact d_le (Nat.zero_le _) (by omega)
    have hbd := hm u hu w
    have he' : ones (u ++ w) = d j + ones w := by rw [ones_append,ho]
    exact ⟨by omega,by omega,by omega, fun hv' =>
      Wide.reduce (mem_filter.mp hu).2.1 hd₀ hl hfp hv'
        (off hA ha hxi hj h25 (hs hu) ((hc _ _ hw).trans hq)) (by omega)⟩
  · rw [he (Mid.credit t)]
    refine (sum_le_sum hf).trans_eq ?_
    rw [← sum_filter,← mul_sum]
  intro g hg
  rw [he (fun i v => test t i g v)]
  exact integrate hA ht (by omega) hs (fun _ hu => (mem_filter.mp hu).2.2) hI
    (fun _ => Mid.tips_free _ _ _ _) hc hd hq hg

theorem earlier (a : Wide.Date N t j) (hA : Seed A) (hi : i < j) (hu : u ∈ family A i)
    (hv : v ∈ block i u.length) (hd : stopped A α N t (u ++ v) ≠ stopped A α N t u) :
    reachable j i := by
  have hj := a.index
  have he := dropped hA (by omega) hu hv hd
  obtain ⟨w,⟨z,rfl⟩,_,hy⟩ := failed_prefix he.1 he.2
  have hmem : u ++ (w ++ z) ∈ family A (i+1) := (mem_family (family_ge hu)).mpr ⟨u,hu,_,hv,rfl⟩
  obtain ⟨hc,_,hs⟩ := family_shape_old hA (by omega) hmem (by have := family_ge hu; omega)
  have h₁ : Yv (u ++ (w ++ z)) ≤ 0.416 * d (i+1) + Active.hi (i+1) := by
    have hh : ((u ++ (w ++ z)).length : ℝ) ≤ 2 * (d (i+1) : ℝ) + Active.hi (i+1) := by
      exact_mod_cast (mem_window.mp hs).2
    rw [Yv,hc]
    linarith only [hh,mul_le_mul_of_nonneg_left L3_gt.le (Nat.cast_nonneg (d (i+1)))]
  have h₂ : -Yv z ≤ 0.585 * (↑(d (i+1) - d i : ℕ) : ℝ) := by
    have hn := (mem_block.mp hv).1
    rw [ones_append] at hn
    have hb : (ones z : ℝ) ≤ (↑(d (i+1) - d i : ℕ) : ℝ) := by exact_mod_cast (by omega : ones z ≤ _)
    rw [Yv]
    linarith only [hb,mul_le_mul_of_nonneg_left L3_lt.le (Nat.cast_nonneg (ones z)),
      (show (ones z : ℝ) ≤ z.length by exact_mod_cast ones_le_length z)]
  rw [Yv_append,Yv_append w] at h₁
  unfold reachable
  exact_mod_cast (show 415 * (↑(d (j+3) - 1 : ℕ) : ℝ) ≤
    52000000 + 416 * (d (i+1) : ℝ) + 1000 * Active.hi (i+1) + 585 * (↑(d (i+1) - d i : ℕ) : ℝ)
    by linarith only [a.skip,hy,h₁,h₂])

private theorem block_receipt (a : Wide.Date N t j) (hlow : 129 ≤ j) (hA : Seed A) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t) (hi' : i < j) :
    Receipt 80000000 N t (d i) (d (i+1))
      (drops A (stopped A α N t) t i) (0.376 * charge j i) := by
  classical
  have hj := a.index
  by_cases hr : reachable j i
  · have h25 : i ≠ 25 := by
      intro he
      subst i
      apply (by decide +kernel : ¬ Wide.reachable 129 25)
      exact (Nat.mul_le_mul_left 415 (Nat.sub_le_sub_right
        (d_le (by omega : 129+3 ≤ j+3) (by omega)) 1)).trans hr
    let β := stopped A α N t
    let h := d (i+1) - d i
    let D := 2 * d (i+1) + hi (i+1)
    let q := nextQ i
    have hh : h ≤ q := Nat.sub_le_sub_right (d_le (by omega) (by omega)) _
    have he : q - h = curQ (i+1) := by
      unfold q h
      rw [next_add (by omega),Nat.add_sub_cancel]
    have hcount : d i + h = d (i+1) := Nat.add_sub_of_le (d_lt (by omega)).le
    have hk : d i + h ≤ Wide.horizon N t :=
      hcount.trans_le ((d_le (by omega : i+1 ≤ j+3) (by omega)).trans a.low)
    rw [charge,ite_eq_left hr, ← card_window (by omega : i < 256), ← hcount]
    unfold drops
    refine stage (D := D) hA ha hxi ht (by omega) h25 hh le_rfl hk (Subset.rfl : window i ⊆ window i) ?_
    intro u hu
    let V := (block i u.length).filter fun v => β (u ++ v) ≠ β u
    let p := fun v => (β u - β (u ++ v)) * scale *
      value t (i+1) (look (i+1)) (curQ (i+1)) (u ++ v)
    have hp : (∑ v ∈ V, p v) = ∑ v ∈ block i u.length, p v := by
      refine sum_subset (filter_subset _ _) ?_
      intro v hv hn
      have hn' : β (u ++ v) = β u := by
        by_contra he'
        exact hn (mem_filter.mpr ⟨hv,he'⟩)
      simp [p,hn']
    change (∑ v ∈ block i u.length, p v) ≤ _
    rw [← hp]
    split
    · have hf (v : BWord) (hv : v ∈ V) :
          v.length ≤ D ∧ ones v = h ∧ v.getLast? = some true ∧
          ∃ w, w <+: v ∧ w.getLast? = some true ∧ level N t i u.length ≤ Yv w := by
        obtain ⟨hm,hn⟩ := mem_filter.mp hv
        obtain ⟨ho,hl,hs⟩ := mem_block.mp hm
        rw [level_eq N t (family_shape hA (by omega) hu).1]
        have ha := dropped hA (by omega) hu hm hn
        exact ⟨(Nat.le_add_left _ _).trans (mem_window.mp hs).2,ho,hl,failed_prefix ha.1 ha.2⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (hits_credit (t := t) (u := u) hh hf) scale_pos.le)
      rw [mul_sum,he]
      refine sum_le_sum fun v hv => ?_
      have hm := (mem_family (family_ge hu)).mpr ⟨u,hu,v,(mem_filter.mp hv).1,rfl⟩
      have hβ := stopped_weighted hA hα N t
      have hx : β u - β (u ++ v) ≤ 1 :=
        (sub_le_self _ (hβ (i+1) (by omega) _ hm).1).trans (hβ i (by omega) _ hu).2
      have hq' := q_look (by omega : i+1 ≤ 256)
      have hval := value_le_ref (by have := look_le (i+1); omega) hq' t (u ++ v)
      exact mul_le_mul (mul_le_of_le_one_left scale_pos.le hx) hval
        (value_nonneg _ _ _ _ _) scale_pos.le
    · rename_i hn
      have hz : V = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hm,hd⟩ := mem_filter.mp hv
        exact hn ⟨(dropped hA (by omega) hu hm hd).1,(family_shape_old hA (by omega) hu h25).2.2⟩
      rw [hz,sum_empty]
  have hz : drops A (stopped A α N t) t i = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have he := not_ne_iff.mp (fun hd => hr (earlier a hA hi' hu hv (α := α) hd))
    rw [he, sub_self,zero_mul,zero_mul]
  rw [hz,charge,ite_eq_right hr,Nat.cast_zero,mul_zero]
  exact Receipt.empty _ _ _ _ _

theorem early (a : Wide.Date N t j) (hlow : 129 ≤ j) (hA : Seed A) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t) (hi : i ≤ j) :
    Receipt 80000000 N t (d 0) (d i)
      (booked A (stopped A α N t) t i) (0.376 * bill j i) := by
  induction i with
  | zero =>
    rw [booked,sum_range_zero,bill,Nat.cast_zero,mul_zero]
    exact Receipt.empty _ _ _ _ _
  | succ i ih =>
    have hj := a.index
    rw [show booked A (stopped A α N t) t (i+1) =
      booked A (stopped A α N t) t i + drops A (stopped A α N t) t i from sum_range_succ _ _,
      bill,Nat.cast_add,mul_add]
    exact (ih (by omega)).join (block_receipt a hlow hA ha hxi hα ht hi)
      (d_le (Nat.zero_le _) (by omega)) (d_lt (by omega)).le

noncomputable def clipped (c : Design) (A : Finset BWord) (β : BWord → ℝ) (t j K : ℕ) :=
  ∑ u ∈ family A j, if u.length ∈ lastWindow j then row c β t j K u else 0

noncomputable def pending (c : Design) (A : Finset BWord) (β : BWord → ℝ) (t j K : ℕ) :=
  ∑ u ∈ family A j, row c β t j K u

theorem last (a : JointClock.Date c N t j) (h25 : j ≠ 25) (hA : Seed A) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t) :
    Wide.Receipt 80000000 N t (d j) (JointClock.horizon c N t)
      (clipped c A (stopped A α N t) t j (JointClock.horizon c N t)) (0.376 * lastCharge j) := by
  have hj := a.index
  let K := JointClock.horizon c N t
  let q := K - d j
  have he : d j + q = K := Nat.add_sub_of_le a.lt.le
  have hw : lastWindow j ⊆ window j := by
    intro S h
    rw [lastWindow,mem_Icc] at h
    rw [mem_window]
    omega
  rw [← last_card (by omega : j < 256)]
  unfold clipped
  have hstep := stage (D := 2*(K+c.shift)+170000) hA ha hxi ht hj h25 (le_refl q)
    a.precision (he.le.trans (le_wide c N t)) hw (f := fun u => if u.length ∈ lastWindow j then
      row c (stopped A α N t) t j K u else 0)
  rw [he] at hstep
  refine hstep ?_
  intro u hu
  by_cases hl : u.length ∈ lastWindow j
  · rw [ite_eq_left hl]
    by_cases ha : Alive N t u
    · rw [ite_eq_left (And.intro ha hl)]
      exact JointClock.last_credit a (family_shape hA (by omega) hu).1
        (stopped_weighted hA hα N t j (by omega) u hu).2
    rw [ite_eq_right (fun h => ha h.1),row,stopped,ite_eq_right ha,mul_zero,zero_mul]
  rw [ite_eq_right hl,ite_eq_right (fun h => hl h.2)]

private theorem row_cost (hA : Seed A) (hβ : Weighted A β) (ht : 1 ≤ t)
    (hj : j < 253) (hK : d j ≤ K) (hqu : K - d j ≤ nextQ j)
    (hS : S ∈ window j) (hs : S ∉ lastWindow j) :
    (∑ u ∈ family A j with u.length = S, row c β t j K u) ≤ 1 / 10^20 := by
  let q := K - d j
  have hq : q ≤ 80000000 := hqu.trans (Wide.grid_data hj).1
  have hv : S + 1300000 < 2*d j := lt_of_not_ge fun h => hs ((last_mem hS).mpr h)
  have hcost := JointClock.late (c := c) hq (Nat.add_sub_of_le hK).symm hv
  have he := hist_pair A β t j q S (suffixLaw q S (finalMark c K))
  have hb : residueAvg q (fun x => hist A β t j q S x * suffixLaw q S (finalMark c K) x) ≤
      waitAvg q (finalMark c K) S := by
    rw [← suffixLaw_avg (final_test c K)]
    refine residueAvg_mono fun x => mul_le_of_le_one_left (suffixLaw_nonneg (final_test c K) q S x) ?_
    exact (hist_cap hA hβ ht (by omega) hqu S x).trans (by norm_num)
  rw [he] at hb
  refine (le_of_eq (sum_congr rfl fun u hu => ?_)).trans (hb.trans hcost)
  rw [row,branch,(mem_filter.mp hu).2,← mul_assoc]

theorem omitted (h25 : j ≠ 25) (hA : Seed A) (hβ : Weighted A β) (ht : 1 ≤ t)
    (hj : j < 253) (hK : d j ≤ K) (hqu : K - d j ≤ nextQ j) :
    pending c A β t j K - clipped c A β t j K ≤ 1 / 10^12 := by
  rw [pending,clipped,← sum_sub_distrib,← sum_fiberwise_of_maps_to
    (s := family A j) (t := window j) (g := List.length)
    (fun _ hu => (family_shape_old hA (by omega) hu h25).2.2)]
  calc
    _ ≤ ∑ _S ∈ window j, (1 / 10^20 : ℝ) := by
      refine sum_le_sum fun S hS => ?_
      by_cases hm : S ∈ lastWindow j
      · have hz (u : BWord) (hu : u ∈ (family A j).filter fun v => v.length = S) :
            u.length ∈ lastWindow j := (mem_filter.mp hu).2.symm ▸ hm
        rw [sum_eq_zero (fun u hu => by rw [ite_eq_left (hz u hu),sub_self])]
        positivity
      refine (le_of_eq (sum_congr rfl fun u hu => ?_)).trans
        (row_cost (c := c) hA hβ ht hj hK hqu hS hm)
      rw [ite_eq_right (fun h => hm ((mem_filter.mp hu).2 ▸ h)),sub_zero]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hh : ((window j).card : ℝ) ≤ 2^23 := by exact_mod_cast (grid_extra (by omega : j < 256)).1
      linarith only [hh]

def Heads (E N t : ℕ) : Prop :=
  ∃ A : Finset BWord, BPrefixFree A ∧
    (∀ p ∈ A, Wide.Entry N t p ∧ 2 * ones p ≤ p.length + E) ∧
    3 / (2:ℝ)^120 ≤ ∑ p ∈ A, (bwt p : ℝ)

private theorem receipt_heads {a : ℕ} {M W : ℝ}
    (h : Wide.Receipt D N t a (JointClock.horizon c N t) M W)
    (hm : 0.00465 - 1 / 10 ^ 12 ≤ M) (hw : W ≤ 1029134.184)
    (hp : Approximation D) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) : Heads c.E N t := by
  obtain ⟨P,q,m,hfirst,hq,hb⟩ := JointClock.extract h hm hw
  have hall : ∀ p ∈ P.image Prod.fst, Wide.First N t p ∧
      ones p + 1 ≤ JointClock.horizon c N t := by
    intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨(hfirst i hi).1,by rw [← Book.count_word]; exact (hfirst i hi).2⟩
  refine ⟨P.image Prod.fst,Wide.first_free (N := N) ht (fun p h => (hall p h).1),?_,?_⟩
  · intro p h
    exact ⟨(hall p h).1.entry ht hN,
      JointClock.excess (hall p h).1 (hall p h).2 (crossing_nonneg ht hN)⟩
  have hg := (hb.mass hp).trans (mul_le_mul_of_nonneg_right (grouped_price hq) (by norm_num))
  have hc : 3 / (2:ℝ)^120 ≤ (573/4096:ℝ) * ∑ p ∈ P.image Prod.fst, canonical p := by
    linarith only [hg]
  simp only [canonical, ← sum_mul] at hc
  linarith only [hc]

theorem date_visit (a : JointClock.Date c N t j) (hlow : 129 ≤ j) (hU : crossingLevel N t ≤ 149999994)
    (hA : Seed A) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (ht : 1 ≤ t) (hn : 2 ^ 1200 * t ≤ N)
    (hm : 0.00465 ≤ booked A (stopped A α N t) t j +
      pending c A (stopped A α N t) t j (JointClock.horizon c N t)) : Visit c.E 120 N t ∧ Heads c.E N t := by
  obtain ⟨J,hj,b⟩ := a.wider hU
  have he := early b (hlow.trans hj) hA ha hxi hα ht hj
  have hx := he.join (last a (by omega) hA ha hxi hα ht)
    (d_le (Nat.zero_le j) (by have := a.index; omega)) a.lt.le
  have ho := omitted (c := c) (by omega) hA (stopped_weighted hA hα N t) ht a.index a.lt.le a.precision
  exact ⟨receipt_visit hx (by linarith only [hm,ho]) (bill_bound hj b.index) approximation ht hn,
    receipt_heads hx (by linarith only [hm,ho]) (bill_bound hj b.index) approximation ht hn⟩

def Forecast (c : Design) (A : Finset BWord) (t : ℕ) : Prop :=
  ∀ β : BWord → ℝ, Weighted A β → Decreasing A β → (∀ u ∈ A, β u = 1) →
    ∀ j K : ℕ, 129 ≤ j → j < 253 → d (j+3) ≤ K → K ≤ d (j+4) →
      0.00465 ≤ booked A β t j + pending c A β t j K

theorem visit_of_forecast (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4) (ht : 1 ≤ t)
    (hn : 2^196641*t ≤ N) (hu : N < 2^150000000*t)
    (h : Forecast c A t) : Visit c.E 120 N t ∧ Heads c.E N t := by
  have hA : Seed A := ⟨ξ,ha⟩
  let α := fun _ : BWord => (1 : ℝ)
  have hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1 := fun _ _ => ⟨zero_le_one,le_rfl⟩
  have h₁ := level_low ht hn
  have h₂ := level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hu.le
  push_cast at h₁ h₂
  have hc : (1959 : ℝ) ≤ c.E := by exact_mod_cast c.low
  obtain ⟨j,hj,a⟩ := JointClock.date_exists (c := c) (N := N) (t := t)
    (by linarith only [h₁]) (by linarith only [h₂]) (by decide : 129 ≤ 252)
    (by rw [Half.dates.2.1]; push_cast; linarith only [h₁,hc])
  refine date_visit a hj (by linarith only [h₂]) hA ha hxi hα ht
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 1200 ≤ 196641))).trans hn) ?_
  exact h _ (stopped_weighted hA hα N t) (stopped_decreasing hA hα N t)
    (stopped_seed hA (by linarith only [h₁]) α) j _ hj a.index a.low a.high

#print axioms stopped_seed
#print axioms stage
#print axioms early
#print axioms omitted
#print axioms date_visit
#print axioms visit_of_forecast

end CollatzLocal.Narrow.DensityRoute.Port.Clock
end