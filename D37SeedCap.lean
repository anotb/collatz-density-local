module

public import D37SeedFeed
public import D37VisitDigits
public import Level.Five.MarkedStreamDefs

/-! Reducing the projected upper bounds to head counts and binomial clock prices. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def Datum.H (d : Datum) (k : ℕ) : Finset BWord :=
  (headsAt d.origin d.h d.lo d.hi).filter fun u => ones u = k
def Datum.weight (d : Datum) : ℝ := (3*2^65*3^d.q)/2^d.h
def Datum.cell (d : Datum) (k : ℕ) : ℝ :=
  scale * (d.H k).card / 2^d.h

def hit (q i : ℕ) (w : BWord) : ℝ :=
  if headResidue q w = ↑(site i) then 1 else 0
def Datum.column (d : Datum) (k i : ℕ) (v : BWord) : ℝ :=
  d.weight * ∑ u ∈ d.H k, hit d.q i (u++v)

open scoped Classical in
def Datum.tail (d : Datum) (k : ℕ) (c : Fin 8) : Finset BWord :=
  (allWords (rest d.h c)).filter fun v =>
    ((Calendar.first c).low ≤ k + ones v ∧ k + ones v ≤ (Calendar.first c).high) ∧
      safe (factor d.h k) v

def Datum.projection (d : Datum) (c : Fin 8) (i : ℕ) : ℝ :=
  proj d.q (fun z =>
    Active.scale * refHead 1560 (family d.origin d.h d.lo d.hi c) z) (↑(site i))

structure Ready (d : Datum) : Prop where
  first : 37 ≤ d.q
  last : d.q ≤ 1200
  count : 37 ≤ d.lo
  spacing : 10000*(3*2^65*3^d.q) ≤ 7*2^d.h

theorem selected_ready {j : ℕ} (hj : useful j) : Ready (datum j) := by
  have all : ∀ i < 22, useful i →
      let d := datum i
      37 ≤ d.q ∧ d.q ≤ 1200 ∧ 37 ≤ d.lo ∧ 10000*(3*2^65*3^d.q) ≤ 7*2^d.h := by
    decide +kernel
  have h : j < 22 := by unfold useful at hj; omega
  obtain ⟨hi,hu,hc,hw⟩ := all j h hj
  exact ⟨hi,hu,hc,hw⟩

variable {d : Datum} {A : Finset ℕ}

theorem hit_total {q : ℕ} (hq : 37 ≤ q) (ha : A ⊆ indices q) (w : BWord) :
    ∑ i ∈ A, hit q i w ≤ 1 := by
  by_cases h : ∃ i ∈ A, headResidue q w = ↑(site i)
  · obtain ⟨i,hi,he⟩ := h
    rw [sum_eq_single_of_mem i hi,hit,ite_eq_left he]
    intro j hj hn
    unfold hit
    apply ite_eq_right
    intro hu
    have h1 := (site_mem hq (ha hi)).1
    have h2 := (site_mem hq (ha hj)).1
    have h3 : site j % 3^q = site i % 3^q :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (hu.symm.trans he)
    rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at h3
    exact hn (site_inj h3)
  push Not at h
  have hz : ∑ i ∈ A, hit q i w = 0 :=
    sum_eq_zero fun i hi => by rw [hit,ite_eq_right (h i hi)]
  rw [hz]
  exact zero_le_one

theorem column_low (hd : Ready d) (ha : A ⊆ indices d.q) (k : ℕ) (v : BWord) :
    ∑ i ∈ A, d.column k i v ≤ (indices d.q).card*d.cell k := by
  simp only [Datum.column,← mul_sum]
  rw [sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ =>
    hit_total hd.first ha (u++v)) (show 0 ≤ d.weight by unfold Datum.weight; positivity)) ?_
  rw [sum_const,nsmul_eq_mul,mul_one,indices,card_range,Nat.cast_pow,Nat.cast_ofNat,
    Datum.cell,Datum.weight,scale]
  have e : (3:ℝ)^d.q = 3^37*3^(d.q-37) := by rw [← pow_add,Nat.add_sub_of_le hd.first]
  rw [e]
  exact le_of_eq (by ring)

theorem column_high (hd : Ready d) (k i : ℕ) (v : BWord) :
    d.column k i v ≤ 0.7507 := by
  let y : ResidueGroup d.q := ↑(site i)-3^k*2⁻¹^d.h*headResidue d.q v
  have hm (u : BWord) (hu : u ∈ d.H k) :
      u.length = d.h ∧ ones u = k ∧ d.origin ≤ (boff u:ℝ) ∧
        (boff u:ℝ) ≤ d.origin+1/2^67 := by
    obtain ⟨h,he⟩ := mem_filter.mp hu
    obtain ⟨hl,_,_,h1,h2,_⟩ := headsAt_mem.mp h
    exact ⟨hl,he,h1.le,h2⟩
  have hc := head_strip_mass (α:=fun _ => 1) (b:=1/2^67) (by positivity) hm
    (fun _ _ => le_rfl) y
  have he : ∑ u ∈ d.H k, hit d.q i (u++v) =
      ∑ u ∈ d.H k, if headResidue d.q u = y then (1:ℝ) else 0 := by
    refine sum_congr rfl fun u hu => ?_
    rw [hit,Marked.headResidue_append,(hm u hu).1,(hm u hu).2.1]
    simp only [y,eq_sub_iff_add_eq]
  rw [Datum.column,he]
  refine (mul_le_mul_of_nonneg_left hc
    (show 0 ≤ d.weight by unfold Datum.weight; positivity)).trans ?_
  have h : (10000:ℝ)*(3*2^65*3^d.q) ≤ 7*2^d.h := by exact_mod_cast hd.spacing
  have h0 : d.weight*(1/2^67 * 2^d.h / 3^d.q) = 3/4 := by
    rw [Datum.weight]
    field_simp
    norm_num
  rw [mul_add,h0,mul_one,Datum.weight]
  rw [add_comm (3/4:ℝ),← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith only [h]

#print axioms selected_ready
#print axioms hit_total
#print axioms column_low
#print axioms column_high

theorem projection_hits (hd : Ready d) (c : Fin 8) (i : ℕ) :
    d.projection c i = ∑ w ∈ family d.origin d.h d.lo d.hi c,
      d.weight * hit d.q i w / 2^(rest d.h c) := by
  have hlow : ∀ c : Fin 8, 1200 ≤ (Calendar.first c).low := by decide +kernel
  rw [Datum.projection,proj_const_mul,refHead]
  unfold headLaw
  rw [proj_sum d.q _ (fun w => bT 1560 (1560-ones w) w (refDensity (1560-ones w)))]
  simp only [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hn : rest d.h c ≤ 3000 :=
    (Nat.sub_le _ _).trans (Calendar.first_bound c).2.le
  have hi := guarded_shape hw hn
  have hlo := hd.last.trans ((hlow c).trans hi.2.1)
  have hhi := (family_residue hd.count c hw).2.1
  rw [proj_bT_low hlo (by omega : 1560-ones w+ones w ≤ 1560),
    residueReduction_natCast,residueAvg_refDensity,hit,hi.1]
  by_cases h : headResidue d.q w = ↑(site i)
  · rw [ite_eq_left h,ite_eq_left h.symm,Active.scale,Datum.weight,pow_add,mul_inv]
    ring
  rw [ite_eq_right h,ite_eq_right (Ne.symm h),mul_zero,mul_zero,zero_div]

theorem projection_columns (hd : Ready d) (c : Fin 8) (i : ℕ) :
    d.projection c i = ∑ k ∈ Icc d.lo d.hi, (∑ v ∈ d.tail k c, d.column k i v)/2^(rest d.h c) := by
  classical
  have hf : BPrefixFree (headsAt d.origin d.h d.lo d.hi) :=
    bPrefixFree_of_length (n:=d.h) (fun _ hw => (headsAt_mem.mp hw).1)
  have hi (w : BWord) (hw : w ∈ headsAt d.origin d.h d.lo d.hi) :
      ones w ∈ Icc d.lo d.hi := by
    obtain ⟨_,hl,hu,_⟩ := headsAt_mem.mp hw
    exact mem_Icc.mpr ⟨hl,hu⟩
  rw [projection_hits hd,family,guarded,seed_prefix_sum hf,
    ← sum_fiberwise_of_maps_to (s:=headsAt d.origin d.h d.lo d.hi) (g:=ones) hi]
  refine sum_congr rfl fun k _ => ?_
  unfold Datum.column
  rw [← mul_sum,sum_comm,mul_sum,sum_div]
  refine sum_congr rfl fun u hu => ?_
  have he := (mem_filter.mp hu).2
  simp only [allowed,he,Datum.tail,mul_sum,sum_div]

theorem tail_bound (d : Datum) (k : ℕ) (c : Fin 8) :
    ((d.tail k c).card:ℝ)/2^(rest d.h c) ≤ slot d.h c k := by
  classical
  let A := (allWords (rest d.h c)).filter fun v =>
    (Calendar.first c).low ≤ k+ones v ∧ k+ones v ≤ (Calendar.first c).high
  have hs : d.tail k c ⊆ A := fun _ hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.1⟩
  rw [slot,chance,nativeAvg,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

def budget (d : Datum) (s : Bid) (A : Finset ℕ) (k : ℕ) : ℝ :=
  if k < s.first then (indices d.q).card*d.cell k else A.card*0.7507

theorem budget_bound (hd : Ready d) (ha : A ⊆ indices d.q) (s : Bid)
    (k : ℕ) (v : BWord) : ∑ i ∈ A, d.column k i v ≤ budget d s A k := by
  unfold budget
  split
  · exact column_low hd ha k v
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s:=A) fun i _ => column_high hd k i v)

theorem projection_bound (hd : Ready d) (ha : A ⊆ indices d.q) (s : Bid) (c : Fin 8) :
    ∑ i ∈ A, d.projection c i ≤ ∑ k ∈ Icc d.lo d.hi, budget d s A k * slot d.h c k := by
  simp only [projection_columns hd]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_div,sum_comm]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun v _ => budget_bound hd ha s k v))
    (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (tail_bound _ _ _) ?_
  unfold budget Datum.cell scale
  split <;> positivity

private theorem translated {q n : ℕ} (hh : q ≤ n) (x : ℕ) (F : ResidueGroup n → ℝ) :
    (∑ v ∈ range (3^(n-q)), F (↑(x+3^q*v : ℕ))) / (↑(3^(n-q):ℕ):ℝ) =
    proj q F (↑x) := by
  rw [select_proj_sum hh,div_eq_inv_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [Nat.cast_add]

theorem avg_projection (hd : Ready d) (i : ℕ) :
    d.avg i = (∑ c, d.projection c i)/8 := by
  have hh := hd.last.trans (by decide : 1200 ≤ 1560)
  have he : d.avg i = proj d.q (signal d.origin d.h d.lo d.hi) (↑(site i)) :=
    translated hh (site i) (signal d.origin d.h d.lo d.hi)
  rw [he]
  unfold signal
  rw [proj_const_mul,proj_sum d.q univ
    (fun k x => Active.scale * refHead 1560 (family d.origin d.h d.lo d.hi k) x)]
  unfold Datum.projection
  ring

theorem avg_budget (hd : Ready d) (ha : A ⊆ indices d.q) (s : Bid) :
    ∑ i ∈ A, d.avg i ≤ ∑ k ∈ Icc d.lo d.hi, budget d s A k * clock d.h k := by
  simp only [avg_projection hd,clock,← mul_div_assoc,mul_sum]
  conv_lhs => rw [← sum_div,sum_comm]
  conv_rhs => rw [← sum_div,sum_comm]
  exact div_le_div_of_nonneg_right (sum_le_sum fun c _ => projection_bound hd ha s c)
    (by norm_num)

#print axioms projection_columns
#print axioms projection_bound
#print axioms avg_budget

def Low (d : Datum) (s : Bid) := (Icc d.lo d.hi).filter fun k => k < s.first
def High (d : Datum) (s : Bid) := (Icc d.lo d.hi).filter fun k => ¬ k < s.first

def Prices (d : Datum) (s : Bid) (c : ℕ → ℝ) : Prop :=
  (∑ k ∈ Low d s, c k * clock d.h k) ≤ s.offset ∧
  (∑ k ∈ High d s, 0.7507 * clock d.h k) ≤ s.slope

theorem upper_of_prices {s : Bid} {c : ℕ → ℝ}
    (hd : Ready d) (hp : Prices d s c)
    (hc : ∀ k ∈ Icc d.lo d.hi, d.cell k ≤ c k) : Upper d s := by
  intro A hA
  refine (avg_budget hd hA s).trans ?_
  rw [← sum_filter_add_sum_filter_not _ (fun k => k < s.first), add_comm _ (s.offset*_)]
  have h1 : (∑ k ∈ Low d s, d.cell k * clock d.h k) ≤ s.offset :=
    (sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (hc k (mem_filter.mp hk).1) (clock_bounds _ _).1).trans hp.1
  refine add_le_add ?_ ?_
  · rw [mul_comm s.offset]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [budget,ite_eq_left (mem_filter.mp hk).2,mul_assoc]
  rw [mul_comm s.slope]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [budget,ite_eq_right (mem_filter.mp hk).2,mul_assoc]

#print axioms upper_of_prices

/-- A fixed native suffix. The native strip is open at the left end. -/
def cutset (ξ : ℝ) (k : ℕ) (v : BWord) : Finset BWord :=
  (allWords 131).filter fun u =>
    ones u + ones v = k ∧ ξ < (boff (u++v):ℝ) ∧ (boff (u++v):ℝ) ≤ ξ + 1/2^67 ∧
    headResidue 37 (u++v) = ↑address

def unit131 : ℝ := scale / 2^131
def cap131 : ℝ := 3/4 + unit131

theorem cutset_bound (ξ : ℝ) (k : ℕ) (v : BWord) :
    unit131 * (cutset ξ k v).card ≤ cap131 := by
  let j := k - ones v
  let a := ξ - 3^j/2^131*(boff v:ℝ)
  let y := (↑address : ResidueGroup 37) - 3^j*2⁻¹^131*headResidue 37 v
  have h (u : BWord) (hu : u ∈ cutset ξ k v) :
      (u.length = 131 ∧ ones u = j ∧ a ≤ (boff u:ℝ) ∧ (boff u:ℝ) ≤ a+1/2^67) ∧
      headResidue 37 u = y := by
    obtain ⟨hl,hc,h1,h2,hy⟩ := mem_filter.mp hu
    rw [mem_allWords] at hl
    have ho : ones u = j := by unfold j; omega
    rw [Marked.headResidue_append,ho,hl] at hy
    rw [boff_append,Rat.cast_add,Rat.cast_mul,bwt,Rat.cast_div,Rat.cast_pow,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_ofNat,ho,hl] at h1 h2
    refine ⟨⟨hl,ho,?_,?_⟩,eq_sub_iff_add_eq.mpr hy⟩
    · unfold a
      linarith only [h1]
    unfold a
    linarith only [h2]
  have hh := head_strip_mass (α:=fun _ => 1) (by norm_num : (0:ℝ) ≤ 1/2^67)
    (fun u hu => (h u hu).1) (fun _ _ => le_rfl) y
  have h0 : ((cutset ξ k v).card:ℝ) ≤ 1/2^67 * 2^131/3^37 + 1 := by
    have he : ∑ u ∈ cutset ξ k v, (1:ℝ) ≤ 1/2^67 * 2^131/3^37 + 1 := by
      refine le_trans (le_of_eq ?_) hh
      refine sum_congr rfl fun u hu => ?_
      rw [ite_eq_left (h u hu).2]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using he
  refine (mul_le_mul_of_nonneg_left h0
    (show 0 ≤ unit131 by unfold unit131 scale; positivity)).trans ?_
  norm_num [unit131,cap131,scale]

def mask (j : ℕ) : ℕ :=
  match j with
  | 29 | 30 | 31 => 1
  | 32 => 2
  | 33 => 4
  | 34 => 8
  | 35 => 17
  | 36 => 22
  | 37 => 30
  | 38 => 38
  | _ => 0

def Mask : Prop :=
  ∀ j < 39, ∀ v : BWord, v.length ≤ 485 → 0 < ones v → (boff v:ℝ) ≤ 8192 →
    (cutset center (j+ones v) v).card ≤ mask j

def cost131 (k i : ℕ) : ℝ :=
  if i+39 ≤ k then cap131 else if i ≤ k then unit131*mask (k-i) else 0

def hist (h k : ℕ) : ℝ :=
  cap131/4096 +
    (∑ i ∈ range (h-131+1), ((h-131).choose i:ℝ)*cost131 k i)/2^(h-131)

theorem cost131_pos (k i : ℕ) : 0 ≤ cost131 k i := by
  unfold cost131 cap131 unit131 scale
  split_ifs <;> positivity

theorem counted (ok : Mask) {k : ℕ} (hk : 39 ≤ k) {v : BWord} (hv : v.length ≤ 485) :
    unit131 * (cutset center k v).card ≤
      cap131*nativeOver 8192 v + cost131 k (ones v) := by
  have hp : 0 ≤ unit131 := by unfold unit131 scale; positivity
  rw [nativeOver]
  split
  · rw [mul_one]
    exact (cutset_bound _ _ _).trans (le_add_of_nonneg_right (cost131_pos _ _))
  next h =>
    rw [mul_zero,zero_add,cost131]
    split
    · exact cutset_bound _ _ _
    next hl =>
      split
      · next hh =>
          have hu := ok (k-ones v) (by omega) v hv (by omega) (le_of_not_gt h)
          rw [Nat.sub_add_cancel hh] at hu
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hp
      next hh =>
        have he : cutset center k v = ∅ := by
          apply eq_empty_of_forall_notMem
          intro u hu
          have h0 := (mem_filter.mp hu).2.1
          omega
        rw [he,card_empty,Nat.cast_zero,mul_zero]

theorem cutset_total (d : Datum) (hh : 131 ≤ d.h) (k : ℕ) :
    (d.H k).card ≤ ∑ v ∈ allWords (d.h-131), (cutset d.origin k v).card := by
  let W := (allWords (d.h-131)).sigma (α:=fun _ => BWord) (cutset d.origin k)
  suffices h : (d.H k).card ≤ W.card by simpa only [W,card_sigma] using h
  refine card_le_card_of_injOn (fun w => (⟨w.drop 131,w.take 131⟩ : Σ _ : BWord, BWord)) ?_ ?_
  · intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨hl,_,_,ha,hb,hr⟩ := headsAt_mem.mp hw
    change (⟨w.drop 131,w.take 131⟩ : Σ _ : BWord, BWord) ∈ W
    refine mem_sigma.mpr ⟨mem_allWords.mpr ?_,mem_filter.mpr ⟨mem_allWords.mpr ?_,?_⟩⟩
    · change (w.drop 131).length = d.h-131
      rw [List.length_drop,hl]
    · change (w.take 131).length = 131
      rw [List.length_take,hl,min_eq_left hh]
    change ones (w.take 131) + ones (w.drop 131) = k ∧ _
    simp only [← ones_append,List.take_append_drop]
    exact ⟨he,ha,hb,hr⟩
  intro u _ v _ e
  have h := congrArg (fun x : Σ _ : BWord, BWord => x.2 ++ x.1) e
  simpa only [List.take_append_drop] using h

theorem cell_total (ok : Mask) (he : d.origin = center)
    (hh : 131 ≤ d.h) (hu : d.h ≤ 616) {k : ℕ} (hk : 39 ≤ k) :
    d.cell k ≤ hist d.h k := by
  let n := d.h-131
  have hc : (d.H k).card ≤ ∑ v ∈ allWords n, (cutset center k v).card := by
    rw [← he]
    exact cutset_total d hh k
  have h0 : ((d.H k).card:ℝ) ≤ ∑ v ∈ allWords n, ((cutset center k v).card:ℝ) := by
    exact_mod_cast hc
  have hm : d.cell k ≤
      nativeAvg n (fun v => unit131 * (cutset center k v).card) := by
    rw [nativeAvg,← mul_sum,Datum.cell,unit131]
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h0 (by unfold scale; positivity : 0 ≤ scale/2^131))
      (by positivity : (0:ℝ) ≤ 2^n))
    have hpow : (2:ℝ)^d.h = 2^131*2^n := by rw [← pow_add,Nat.add_sub_of_le hh]
    rw [hpow]
    exact le_of_eq (by ring)
  have ha : d.cell k ≤ nativeAvg n (fun v => cap131*nativeOver 8192 v+cost131 k (ones v)) := by
    refine hm.trans (nativeAvg_mono fun v hv => counted ok hk ?_)
    rw [mem_allWords] at hv
    unfold n at hv
    omega
  refine ha.trans ?_
  rw [nativeAvg,sum_add_distrib,← mul_sum,add_div,mul_div_assoc,
    Kraw.sum_words_count n (cost131 k),hist]
  have hpos : 0 ≤ cap131 := by unfold cap131 unit131 scale; positivity
  exact add_le_add (by simpa only [nativeAvg,mul_one_div] using
    mul_le_mul_of_nonneg_left (tail8192 n) hpos) le_rfl


def coarseBid (i : ℕ) : Bid :=
  {bid i with b := if i = 50 then 13045121199 else if i = 53 then 198972829650
                   else 629296052099}

def Chosen (i : ℕ) : Prop := i = 50 ∨ i = 53 ∨ i = 61

theorem chosen_spec {i : ℕ} (hi : Chosen i) :
    (coarseBid i).sound (datum (bid i).row) (Prior.Bank.wOf i) (Prior.Bank.ppm i) ∧
    ((bid i).row = 20 ∨ (bid i).row = 21) ∧ (datum (bid i).row).h = 616 ∧
    (datum (bid i).row).pin = 1 ∧ 39 ≤ (datum (bid i).row).lo := by
  rcases hi with h|h|h <;> rw [h] <;> decide +kernel

def LitePrices : Prop :=
  ∀ i, Chosen i → Prices (datum (bid i).row) (coarseBid i) (hist 616)

theorem reduced_three (ht : TrioRows) (ok : Mask) (hp : LitePrices) :
    Three Calendar.Pass := by
  intro i hi
  have hk : i < 77 := by omega
  obtain ⟨hu,hj,hq,_⟩ := bids_correct i hk
  obtain ⟨hs,hjh,hh,hpin,hl⟩ := chosen_spec hi
  obtain ⟨h0,h1,_⟩ := Prior.Bank.fee_spec hk
  rw [← hq] at h0 h1 ⊢
  refine offer hj h0 h1 hs ?_ (ht _ hjh).1 (ht _ hjh).2
  refine upper_of_prices (selected_ready hu) (hp i hi) ?_
  intro k hk'
  have ho : (datum (bid i).row).origin = center := by rw [Datum.origin,ite_eq_left hpin]
  rw [← hh]
  exact cell_total ok ho (by omega) hh.le (hl.trans (mem_Icc.mp hk').1)

/-- Every candidate at length 131 is in a common residue class and a
half-open interval. No assumption on the residue of the future is used. -/
def ShortMask : Prop :=
  ∀ j < 39, ∀ y : ResidueGroup 37, ∀ A ⊆ allWords 131,
    (∀ u ∈ A, ones u = j ∧
      center - 8192*3^j/2^131 < (boff u:ℝ) ∧ (boff u:ℝ) ≤ center+1/2^67 ∧
      headResidue 37 u = ↑address-3^j*y) →
    (∀ u ∈ A, ∀ w ∈ A, (boff u:ℝ) < (boff w:ℝ) + 1/2^67) →
    A.card ≤ mask j

theorem ShortMask.sufficient (h : ShortMask) : Mask := by
  intro j hj v _ _ hv
  let a := 3^j/2^131*(boff v:ℝ)
  have ha : 0 ≤ a := by
    have h0 : 0 ≤ (boff v:ℝ) := Rat.cast_nonneg.mpr (boff_nonneg v)
    unfold a
    positivity
  have hb : a ≤ 8192*3^j/2^131 := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 3^j/2^131 by positivity)]
  have hw (u : BWord) (hu : u ∈ cutset center (j+ones v) v) :
      ones u = j ∧ center < (boff u:ℝ)+a ∧ (boff u:ℝ)+a ≤ center+1/2^67 ∧
      headResidue 37 u = ↑address - 3^j*(2⁻¹^131*headResidue 37 v) := by
    obtain ⟨hl,hc,h1,h2,hy⟩ := mem_filter.mp hu
    rw [mem_allWords] at hl
    have ho : ones u = j := Nat.add_right_cancel hc
    rw [Marked.headResidue_append,ho,hl,mul_assoc] at hy
    rw [boff_append,Rat.cast_add,Rat.cast_mul,bwt,Rat.cast_div,Rat.cast_pow,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_ofNat,ho,hl] at h1 h2
    exact ⟨ho,h1,h2,eq_sub_iff_add_eq.mpr hy⟩
  refine h j hj (2⁻¹^131*headResidue 37 v) _ (filter_subset _ _) ?_ ?_
  · intro u hu
    obtain ⟨ho,h1,h2,hy⟩ := hw u hu
    exact ⟨ho,by linarith only [h1,hb],by linarith only [h2,ha],hy⟩
  intro u hu w hw'
  linarith only [(hw u hu).2.2.1,(hw w hw').2.1]

theorem short_three (ht : TrioRows) (ok : ShortMask) (hp : LitePrices) :
    Three Calendar.Pass := reduced_three ht ok.sufficient hp

#print axioms cutset_bound
#print axioms counted
#print axioms cutset_total
#print axioms cell_total
#print axioms chosen_spec
#print axioms short_three
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end

/-! The six q=340 binomial inequalities from a weighted integer polynomial. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Price
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Calendar.Digits
noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

def B : ℕ := 2^2720
def U : ℕ := 3^38
def V : ℕ := 3*2^64+U

theorem base : 1 < B := by decide +kernel
theorem unit_eq : unit131 = (U:ℝ)/2^66 := by norm_num [unit131,scale,U]
theorem cap_eq : cap131 = (V:ℝ)/2^66 := by norm_num [cap131,unit131,scale,V,U]

def stripe (j : ℕ) := if 39 ≤ j then V else U*mask j
def digit (k i : ℕ) := if i ≤ k then stripe (k-i) else 0
def coeff (k : ℕ) := V*2^473 + ∑ v ∈ allWords 485, digit k (ones v)

theorem stripe_bound (j : ℕ) : stripe j ≤ 2^66 := by
  have h : ∀ j < 39, stripe j ≤ 2^66 := by decide +kernel
  rcases lt_or_ge j 39 with hj|hj
  · exact h j hj
  rw [stripe,ite_eq_left hj]
  decide +kernel

theorem coeff_bound (k : ℕ) : coeff k ≤ 2^552 := by
  refine le_trans (b:=V*2^473+∑ _v ∈ allWords 485, (2:ℕ)^66)
    (Nat.add_le_add_left (sum_le_sum fun v _ => ?_) _) ?_
  · unfold digit
    split
    · exact stripe_bound _
    exact Nat.zero_le _
  rw [sum_const,card_allWords,nsmul_eq_mul]
  decide +kernel

theorem digit_eq (k i : ℕ) : cost131 k i = (digit k i:ℝ)/2^66 := by
  by_cases hi : i+39 ≤ k
  · rw [cost131,ite_eq_left hi,digit,ite_eq_left (by omega : i ≤ k),stripe,
      ite_eq_left (by omega : 39 ≤ k-i),cap_eq]
  by_cases hl : i ≤ k
  · rw [cost131,ite_eq_right hi,ite_eq_left hl,digit,ite_eq_left hl,stripe,
      ite_eq_right (by omega : ¬39 ≤ k-i),Nat.cast_mul,unit_eq]
    ring
  rw [cost131,ite_eq_right hi,ite_eq_right hl,digit,ite_eq_right hl,Nat.cast_zero,zero_div]

theorem hist_eq (k : ℕ) : hist 616 k = (coeff k:ℝ)/2^551 := by
  rw [hist,show (616:ℕ)-131 = 485 from rfl,← Kraw.sum_words_count 485 (cost131 k),cap_eq]
  simp only [digit_eq,← sum_div,coeff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_sum]
  ring

def firstDigits : ℕ → ℕ
  | 0 => 0
  | n+1 => firstDigits n + stripe n * B^n

theorem first_eq (n : ℕ) : firstDigits n = ∑ j ∈ range n, stripe j * B^j := by
  induction n with
  | zero => simp [firstDigits]
  | succ n ih => rw [firstDigits,ih,sum_range_succ]

def palette : ℕ := firstDigits 39 + V*B^39*geo B 276
def full : ℕ := (B+1)^485*palette
def blocks (l u : ℕ) := B^l*geo B (u+1-l)
def lower (l u : ℕ) := V*2^473*blocks l u + band B l u full

private theorem palette_aux (b n : ℕ) (hb : 1 < b) :
    (∑ j ∈ range 39, stripe j*b^j) + V*b^39*geo b n =
      ∑ j ∈ range (39+n), stripe j*b^j := by
  rw [sum_range_add,geo_eq hb,mul_sum]
  refine congrArg ((∑ j ∈ range 39, stripe j*b^j) + ·) ?_
  refine sum_congr rfl fun j _ => ?_
  rw [stripe,ite_eq_left (Nat.le_add_right 39 j),pow_add,mul_assoc]

theorem palette_eq : palette = ∑ j ∈ range 315, stripe j * B^j :=
  (congrArg (· + V * B^39 * geo B 276) (first_eq 39)).trans (palette_aux B 276 base)

theorem blocks_eq (l u : ℕ) : blocks l u = ∑ j ∈ Icc l u, B^j := by
  rw [blocks,geo_code base,code,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← pow_add,Nat.add_sub_of_le (mem_Icc.mp hj).1]

private theorem product_eq (b n : ℕ) (A : Finset ℕ) (f : ℕ → ℕ) :
    (b+1)^n * (∑ j ∈ A, f j * b^j) =
    ∑ x ∈ allWords n ×ˢ A, f x.2 * b^(ones x.1+x.2) := by
  rw [← Calendar.Digits.bits,sum_product,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,pow_add]

theorem full_eq : full =
    ∑ x ∈ allWords 485 ×ˢ range 315, stripe x.2 * B^(ones x.1+x.2) :=
  (congrArg ((B+1)^485 * ·) palette_eq).trans (product_eq B 485 (range 315) stripe)

theorem full_sum : (∑ x ∈ allWords 485 ×ˢ range 315, stripe x.2) < B := by
  apply lt_of_le_of_lt (sum_le_sum fun x _ => stripe_bound x.2)
  rw [sum_const,card_product,card_range,card_allWords,smul_eq_mul]
  decide +kernel

theorem coefficient {k : ℕ} (hk : k < 315) :
    (∑ x ∈ allWords 485 ×ˢ range 315 with ones x.1+x.2 = k,
      stripe x.2 * B^(ones x.1+x.2)) =
    (∑ v ∈ allWords 485, digit k (ones v)) * B^k := by
  rw [sum_filter,sum_product,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : ones v ≤ k
  · rw [sum_eq_single_of_mem (k-ones v) (mem_range.mpr (by omega : k-ones v < 315)),
      ite_eq_left (Nat.add_sub_of_le h),Nat.add_sub_of_le h,digit,ite_eq_left h]
    intro j _ hj
    exact ite_eq_right (by omega : ¬ ones v+j = k)
  rw [digit,ite_eq_right h,zero_mul]
  exact sum_eq_zero fun j _ => ite_eq_right (by omega : ¬ ones v+j = k)

private theorem partition {α : Type*} (A : Finset α) (l u : ℕ) (d f : α → ℕ) :
    (∑ x ∈ A with l ≤ d x ∧ d x ≤ u, f x) =
    ∑ k ∈ Icc l u, ∑ x ∈ A with d x = k, f x := by
  let S := A.filter fun x => l ≤ d x ∧ d x ≤ u
  have h (x : α) (hx : x ∈ S) : d x ∈ Icc l u := mem_Icc.mpr (mem_filter.mp hx).2
  rw [← sum_fiberwise_of_maps_to (s:=S) (g:=d) h]
  refine sum_congr rfl fun k hk => ?_
  have ht : S.filter (fun x => d x = k) = A.filter (fun x => d x = k) := by
    ext x
    simp only [S,mem_filter]
    exact ⟨fun he => ⟨he.1.1,he.2⟩, fun he => ⟨⟨he.1, by rw [he.2]; exact mem_Icc.mp hk⟩,he.2⟩⟩
  rw [ht]

theorem packed_low {l u : ℕ} (hl : l ≤ u+1) (hu : u < 315) :
    lower l u = ∑ k ∈ Icc l u, coeff k * B^k := by
  rw [lower,full_eq,band_weighted base.le full_sum (fun x => ones x.1+x.2) hl,
    partition _ l u (fun x : BWord × ℕ => ones x.1+x.2),
    blocks_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [coefficient ((mem_Icc.mp hk).2.trans_lt hu),coeff,add_mul]

theorem packed_high (l u : ℕ) :
    blocks l u = ∑ k ∈ Icc l u, 1 * B^k := by simp only [one_mul,blocks_eq]

def pool (P : ℕ) (c : Fin 8) :=
  band B (Calendar.first c).low (Calendar.first c).high (P*(B+1)^(rest 616 c)) % (B-1)

def eight (P : ℕ) := ∑ c : Fin 8, pool P c * 2^(2147-rest 616 c)

theorem dates : ∀ c : Fin 8,
    (Calendar.first c).low ≤ (Calendar.first c).high + 1 ∧ rest 616 c ≤ 2147 := by
  decide +kernel

variable {P : ℕ} {A : Finset ℕ} {w : ℕ → ℕ}

theorem pool_eq (he : P = ∑ k ∈ A, w k * B^k)
    (hs : ∑ k ∈ A, w k ≤ 2^561) (c : Fin 8) :
    pool P c = ∑ k ∈ A, ∑ v ∈ allWords (rest 616 c),
      if (Calendar.first c).low ≤ k+ones v ∧ k+ones v ≤ (Calendar.first c).high then w k else 0 := by
  let S := A ×ˢ allWords (rest 616 c)
  have hb : (∑ x ∈ S, w x.1) < B-1 := by
    simp only [S,sum_product,sum_const,card_allWords,smul_eq_mul,← mul_sum]
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (dates c).2) hs) ?_
    decide +kernel
  have hw : P*(B+1)^(rest 616 c) = ∑ x ∈ S, w x.1 * B^(x.1+ones x.2) := by
    rw [he,← Calendar.Digits.bits,sum_mul]
    unfold S
    rw [sum_product]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_sum,pow_add,mul_assoc]
  rw [pool,hw,mass_band base hb (fun x => x.1+ones x.2) (dates c).1,
    sum_filter]
  unfold S
  rw [sum_product]

theorem pool_real (he : P = ∑ k ∈ A, w k * B^k)
    (hs : ∑ k ∈ A, w k ≤ 2^561) (c : Fin 8) :
    (pool P c:ℝ)/2^(rest 616 c) = ∑ k ∈ A, (w k:ℝ) * slot 616 c k := by
  rw [pool_eq he hs,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun k _ => ?_
  unfold slot chance nativeAvg
  rw [← mul_div_assoc,Nat.cast_sum,mul_sum]
  refine congrArg (fun y : ℝ => y/2^(rest 616 c)) (sum_congr rfl fun v _ => ?_)
  split <;> simp

theorem eight_eq (he : P = ∑ k ∈ A, w k * B^k)
    (hs : ∑ k ∈ A, w k ≤ 2^561) :
    (eight P:ℝ)/2^2150 = ∑ k ∈ A, (w k:ℝ) * clock 616 k := by
  simp only [eight,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div,
    clock,← mul_div_assoc,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have h : (2:ℝ)^2150 = 2^(2147-rest 616 c) * (2^(rest 616 c)*8) := by
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (dates c).2]
    norm_num
  rw [h]
  have h' := pool_real he hs c
  rw [← sum_div,← h']
  field_simp

theorem sum_bound {l u : ℕ} (hu : u < 315)
    (hh : ∀ k, w k ≤ 2^552) :
    ∑ k ∈ Icc l u, w k ≤ 2^561 := by
  refine (sum_le_sum fun k _ => hh k).trans ?_
  rw [sum_const,Nat.card_Icc,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (show u+1-l ≤ 315 by omega)).trans (by decide +kernel)

theorem low_sum {l u : ℕ} (hl : l ≤ u+1) (hu : u < 315) :
    (∑ k ∈ Icc l u, hist 616 k * clock 616 k) = (eight (lower l u):ℝ)/2^2701 := by
  rw [show (2:ℝ)^2701 = 2^2150*2^551 from (pow_add (2:ℝ) 2150 551),
    div_mul_eq_div_div, eight_eq (packed_low hl hu) (sum_bound hu coeff_bound),sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [hist_eq]
  ring

theorem high_sum {l u : ℕ} (hu : u < 315) :
    (∑ k ∈ Icc l u, 0.7507 * clock 616 k) = 0.7507 * ((eight (blocks l u):ℝ)/2^2150) := by
  rw [eight_eq (w:=fun _ => 1) (packed_high l u)
    (sum_bound hu (fun _ => by decide +kernel)),mul_sum]
  simp only [Nat.cast_one,one_mul]

def checks (s : Bid) (h : ℕ) : Prop :=
  eight (lower 188 (s.first-1)) * 10^12 ≤ s.b*2^2701 ∧
  7507 * eight (blocks s.first h) * 10^12 ≤ s.a*10000*2^2150

instance (s : Bid) (h : ℕ) : Decidable (checks s h) := by unfold checks; infer_instance

theorem prices {s : Bid} {z : Datum}
    (hl : z.lo = 188) (hh : z.h = 616) (hua : z.hi < 315)
    (hf : 188 ≤ s.first) (huf : s.first ≤ z.hi)
    (hc : checks s z.hi) : Prices z s (hist 616) := by
  have h1 : Low z s = Icc 188 (s.first-1) := by
    ext k
    simp only [Low,mem_filter,mem_Icc]
    omega
  have h2 : High z s = Icc s.first z.hi := by
    ext k
    simp only [High,mem_filter,mem_Icc]
    omega
  rw [Prices,h1,h2,hh,low_sum (by omega : 188 ≤ s.first-1+1) (by omega),
    high_sum hua,Bid.offset,Bid.slope]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hc.1
  have h : (7507:ℝ)*eight (blocks s.first z.hi)*10^12 ≤ (s.a:ℝ)*10000*2^2150 := by
    exact_mod_cast hc.2
  linarith only [h]


#print axioms hist_eq
#print axioms packed_low
#print axioms pool_real
#print axioms eight_eq
#print axioms prices
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Price
end
