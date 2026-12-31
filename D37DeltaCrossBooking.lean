module
public import D37ClockBooking
import all ClockFinish
import all BookingIntegration
import all ClockMark

/-! A smaller integration bound on the early crossing dates permits
a smaller positive mass without changing the 120-bit completion. -/
@[expose] public section
namespace CollatzLocal.Narrow.Fourth
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
open Finset CollatzPosDens Five Descent

variable {D : ℕ} {ι : Type*} {P : Finset ι} {q : ι → ℝ} {m : ι → ℕ} {x : ι → ℤ}

structure CrossAccounts (D : ℕ) (P : Finset ι) (q : ι → ℝ) (m : ι → ℕ) (x : ι → ℤ) : Prop where
  nonneg : ∀ i ∈ P, 0 ≤ q i
  depth : ∀ i ∈ P, m i ≤ D
  booked : 0.00265 - 1 / 10 ^ 12 ≤ ∑ i ∈ P, q i * refDensity (m i) (x i)
  integrate : ∀ f : ResidueGroup D → ℝ, (∀ y, 0 ≤ f y) →
    ∑ i ∈ P, q i * proj (m i) f (x i) ≤ 362000 * residueAvg D f

private theorem cross_proj_sq (k : ℕ) (f : ResidueGroup D → ℝ) (x : ResidueGroup D) :
    (proj k f x) ^ 2 ≤ proj k (fun y => f y ^ 2) x := by
  let a := proj k f x
  have h := proj_mono k (f := fun y => 2 * a * f y - a ^ 2) (g := fun y => f y ^ 2)
    (fun y => by linarith only [sq_nonneg (a - f y)]) x
  rw [proj_sub, proj_const_mul, proj_const] at h
  dsimp only [a] at h
  linarith only [h]

private theorem CrossAccounts.first (h : CrossAccounts D P q m x) {Z : ResidueGroup D → ℝ}
    (he : residueAvg D (fun y => |refDensity D y - Z y|) ≤ 29109 / 10 ^ 15) :
    0.002639 ≤ ∑ i ∈ P, q i * proj (m i) Z (x i) := by
  let f := fun y => |refDensity D y - Z y|
  have hcost := h.integrate f (fun y => abs_nonneg _)
  have hb : (∑ i ∈ P, q i * refDensity (m i) (x i)) -
      (∑ i ∈ P, q i * proj (m i) Z (x i)) ≤ ∑ i ∈ P, q i * proj (m i) f (x i) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i hi)
    have hm := proj_mono (m i) (f := fun y => refDensity D y - Z y) (g := f)
      (fun y => le_abs_self _) (x i)
    rw [proj_sub_apply, ref_proj (h.depth i hi), residueReduction_intCast] at hm
    exact hm
  change residueAvg D f ≤ 29109 / 10 ^ 15 at he
  linarith only [h.booked, hb, hcost, he]

private theorem CrossAccounts.second (h : CrossAccounts D P q m x) {Z : ResidueGroup D → ℝ}
    (he : residueAvg D (fun y => Z y ^ 2) ≤ 8065) :
    ∑ i ∈ P, q i * (proj (m i) Z (x i)) ^ 2 ≤ 362000 * 8065 := by
  refine le_trans ?_ ((h.integrate (fun y => Z y ^ 2) (fun y => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num)))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (cross_proj_sq _ _ _) (h.nonneg i hi)

theorem CrossAccounts.mass (h : CrossAccounts D P q m x) (ha : Approximation D) :
    (0.002639 : ℝ) ^ 2 ≤ (∑ i ∈ P, q i) * (362000 * 8065) := by
  obtain ⟨Z,h₂,h₁⟩ := ha
  let f := fun i => proj (m i) Z (x i)
  let a := fun i => Real.sqrt (q i)
  have he (i : ι) (hi : i ∈ P) : a i ^ 2 = q i := Real.sq_sqrt (h.nonneg i hi)
  have hcs := sum_mul_sq_le_sq_mul_sq P a (fun i => a i * f i)
  have hleft : (∑ i ∈ P, a i * (a i * f i)) = ∑ i ∈ P, q i * f i := by
    exact sum_congr rfl fun i hi => by rw [← mul_assoc, ← sq, he i hi]
  have hright : (∑ i ∈ P, (a i * f i) ^ 2) = ∑ i ∈ P, q i * f i ^ 2 := by
    exact sum_congr rfl fun i hi => by rw [mul_pow, he i hi]
  rw [hleft, hright, sum_congr rfl he] at hcs
  exact (pow_le_pow_left₀ (by norm_num) (h.first h₁) 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left (h.second h₂) (sum_nonneg h.nonneg)))


namespace JointClock
open CollatzPosDens.Level.FixedTime Five Active Completion
variable {N t : ℕ} {c : Design}
set_option exponentiation.threshold 2500
private theorem cross_extract {a b : ℕ} {M W : ℝ} (h : Wide.Receipt D N t a b M W) (hm : 0.00265 - 1 / 10 ^ 12 ≤ M)
    (hw : W ≤ 362000) : ∃ (P : Finset CrossingIndex) (q : CrossingIndex → ℝ) (m : CrossingIndex → ℕ),
      (∀ i ∈ P, Wide.First N t i.1 ∧ ones (crossingWord i) ≤ b) ∧
      (∀ i ∈ P, q i ≤ crossingPrice i) ∧ CrossAccounts D P q m (crossingSource t) := by
  classical
  obtain ⟨P,m,hp,ha,hb⟩ := h
  let R := P.filter fun w => BValid (t : ℚ) w
  have hex (w : BWord) (hr : w ∈ R) : ∃ i, crossingWord i = w ∧ Wide.First N t i.1 :=
    (hp w (mem_filter.mp hr).1).2.2.2 (mem_filter.mp hr).2
  choose! index hi using hex
  have inj : Set.InjOn index (R : Set BWord) := fun x hx y hy he =>
    (hi x hx).1.symm.trans ((congrArg crossingWord he).trans (hi y hy).1)
  have sum (F : ℕ → ℤ → ℝ) :
      (∑ i ∈ R.image index, crossingPrice i * F (m (crossingWord i)) (crossingSource t i)) =
        Active.scale * ∑ w ∈ P, rawTerm t w * F (m w) (bsrc w t).num := by
    have he : (∑ w ∈ R, rawTerm t w * F (m w) (bsrc w t).num) =
        ∑ w ∈ P, rawTerm t w * F (m w) (bsrc w t).num := by
      refine sum_subset (filter_subset _ _) fun w hu hn => ?_
      have hz : ¬ BValid (t : ℚ) w := fun h => hn (mem_filter.mpr ⟨hu,h⟩)
      simp [rawTerm,hz]
    rw [sum_image inj, ← he,mul_sum]
    refine sum_congr rfl fun w hr => ?_
    rw [crossingPrice,crossingSource,(hi w hr).1,rawTerm,ite_eq_left (mem_filter.mp hr).2,Active.scale,
      mul_assoc (3 * 2^65 : ℝ)]
  refine ⟨R.image index, crossingPrice, fun i => m (crossingWord i), ?_, fun _ _ => le_rfl,
    fun i _ => (crossingPrice_pos i).le, ?_, ?_, ?_⟩
  · intro i h
    obtain ⟨w,hr,rfl⟩ := mem_image.mp h
    exact ⟨(hi w hr).2, by rw [(hi w hr).1]; exact (hp w (mem_filter.mp hr).1).2.1⟩
  · intro i h
    obtain ⟨w,hr,rfl⟩ := mem_image.mp h
    rw [(hi w hr).1]
    exact (hp w (mem_filter.mp hr).1).2.2.1
  · rw [sum (fun d y => refDensity d (y : ResidueGroup d))]
    exact hm.trans ha
  intro f hf
  rw [sum (fun d y => proj d f (y : ResidueGroup D))]
  exact (hb f hf).trans (mul_le_mul_of_nonneg_right hw
    (by rw [residueAvg_def]; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => hf x)))

theorem cross_receipt {a : ℕ} {M W : ℝ}
    (h : Wide.Receipt D N t a (horizon c N t) M W)
    (hm : 0.00265 - 1 / 10 ^ 12 ≤ M) (hw : W ≤ 362000)
    (ha : Approximation D) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) : Visit c.E 120 N t := by
  obtain ⟨P,q,m,hp,hq,hb⟩ := cross_extract h hm hw
  refine assemble (A := P.image Prod.fst) ht hN ?_ ?_
  · intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨(hp i hi).1, by rw [← Book.count_word]; exact (hp i hi).2⟩
  have hg := (hb.mass ha).trans (mul_le_mul_of_nonneg_right (grouped_price hq) (by norm_num))
  linarith only [hg]


#print axioms cross_receipt
end JointClock
end CollatzLocal.Narrow.Fourth
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Cross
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
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {A U : Finset BWord} {α β : BWord → ℝ} {N t i j D h q K S b : ℕ} {u v w : BWord}
  {f : ResidueGroup D → ℝ} {I : Finset ℕ} {ξ : ℝ} {c : Design}

private theorem block_receipt (a : Wide.Date N t j) (hlow : 124 ≤ j) (hA : Seed A) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t) (hi' : i < j) :
    Receipt 80000000 N t (d i) (d (i+1))
      (drops A (stopped A α N t) t i) (0.376 * charge j i) := by
  classical
  have hj := a.index
  by_cases hr : reachable j i
  · have h25 : i ≠ 25 := by
      intro he
      subst i
      apply (by decide +kernel : ¬ Wide.reachable 124 25)
      exact (Nat.mul_le_mul_left 415 (Nat.sub_le_sub_right
        (d_le (by omega : 124+3 ≤ j+3) (by omega)) 1)).trans hr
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

theorem early (a : Wide.Date N t j) (hlow : 124 ≤ j) (hA : Seed A) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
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


private theorem bills (hl : 124 ≤ j) (hu : j ≤ 138) :
    376 * (bill j j + lastCharge j) ≤ 362000000 := by
  have h : ∀ i < 15,
      376 * (bill (i+124) (i+124) + lastCharge (i+124)) ≤ 362000000 := by decide +kernel
  simpa only [Nat.sub_add_cancel hl] using h (j-124) (by omega)

private theorem integrated {J : ℕ} (hl : 124 ≤ j) (hu : j ≤ 138) (hj : j ≤ J) (hJ : J < 253) :
    0.376 * (bill J j : ℝ) + 0.376 * lastCharge j ≤ 362000 := by
  have mono (i : ℕ) : charge J i ≤ charge j i := by
    have hp : reachable J i → reachable j i := fun hr =>
      (Nat.mul_le_mul_left 415 (Nat.sub_le_sub_right
        (d_le (by omega : j+3 ≤ J+3) (by omega)) 1)).trans hr
    unfold charge
    split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | solve_by_elim
  have hb (i : ℕ) : bill J i ≤ bill j i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact Nat.add_le_add ih (mono i)
  have hi : 376 * (bill J j + lastCharge j) ≤ 362000000 :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hb j) _)).trans (bills hl hu)
  have hv : (376:ℝ) * (bill J j + (lastCharge j:ℝ)) ≤ 362000000 := by exact_mod_cast hi
  linarith only [hv]

theorem date_visit (a : JointClock.Date c N t j) (hlow : 124 ≤ j) (hjmax : j ≤ 138) (hU : crossingLevel N t ≤ 149999994)
    (hA : Seed A) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (ht : 1 ≤ t) (hn : 2 ^ 1200 * t ≤ N)
    (hm : 0.00265 ≤ booked A (stopped A α N t) t j +
      pending c A (stopped A α N t) t j (JointClock.horizon c N t)) : Visit c.E 120 N t := by
  obtain ⟨J,hj,b⟩ := a.wider hU
  have he := early b (hlow.trans hj) hA ha hxi hα ht hj
  have hx := he.join (last a (by omega) hA ha hxi hα ht)
    (d_le (Nat.zero_le j) (by have := a.index; omega)) a.lt.le
  have ho := omitted (c := c) (by omega) hA (stopped_weighted hA hα N t) ht a.index a.lt.le a.precision
  exact JointClock.cross_receipt hx (by linarith only [hm,ho])
    (integrated hlow hjmax hj b.index) approximation ht hn

#print axioms date_visit
end CollatzLocal.Narrow.DensityRoute.Port.Clock.Cross
end
