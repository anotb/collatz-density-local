module

public import Level.Count.Selection.SelectFrames
public import Level.Count.Selection.SelectOffset
public import Level.Count.Selection.SelectCells
public import Level.Count.Comparison.ErrorStrip
public import Level.Count.Selection.SelectFourier
public import Level.Count.Selection.SelectFactor
public import Level.Five.KrawPhaseWord
public import Level.Count.Selection.SelectShift
public import Level.Count.Selection.SelectResidual
public import Level.Count.Selection.SelectTotal

/-! # The native forecast at all 45 bit cuts -/

-- The largest finite horizon is 4,223 bits.
set_option maxRecDepth 6144
set_option exponentiation.threshold 2500

/-!
# Separating the binary heads from their clocked continuations

Counts are taken through the cut. A head need not end in a one.
The last one belongs to the suffix since the cut precedes every
eligible clock time.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option maxRecDepth 4096
attribute [local irreducible] nativeInitial frameWords wordsUpTo

variable {P : Finset BWord} {H i : ℕ} {w u v : BWord}

def frameCounts (H : ℕ) : Finset ℕ := Icc 434 (min 2043 (519 + (H - 1028)))

noncomputable def frameHeads (P : Finset BWord) (H i : ℕ) : Finset BWord :=
  (allWords H).filter fun u => ones u = i ∧ u.take 1028 ∈ P ∧
    (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79

def frameSuffixes (H i : ℕ) : Finset BWord :=
  (wordsUpTo 4223).filter fun v => i + ones v = 2044 ∧ v.getLast? = some true ∧
    4088 ≤ H + v.length ∧ H + v.length ≤ 4223

theorem mem_frameHeads :
    u ∈ frameHeads P H i ↔ u.length = H ∧ ones u = i ∧ u.take 1028 ∈ P ∧
      (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79 := by
  rw [frameHeads, mem_filter, mem_allWords]

theorem mem_frameSuffixes :
    v ∈ frameSuffixes H i ↔ i + ones v = 2044 ∧ v.getLast? = some true ∧
      4088 ≤ H + v.length ∧ H + v.length ≤ 4223 := by
  rw [frameSuffixes, mem_filter, mem_wordsUpTo]
  exact and_iff_right_of_imp fun h => (Nat.le_add_left _ _).trans h.2.2.2

theorem frameHeads_strip (hp : NativePrep P) (hu : u ∈ frameHeads P H i) :
    u.length = H ∧ ones u = i ∧ 59 / 64 ≤ (boff u : ℝ) ∧
      (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79 := by
  obtain ⟨hl, hd, ht, he⟩ := mem_frameHeads.mp hu
  exact ⟨hl, hd, (hp _ ht).2.2.2.1.le.trans (native_take_le _ _), he⟩

theorem frameHeads_residue (hp : NativePrep P) (hu : u ∈ frameHeads P H i) :
    headResidue 41 u = ↑(23967703934892055739 : ℕ) := by
  obtain ⟨_, hl, _, _, _, he⟩ := hp _ (mem_frameHeads.mp hu).2.2.1
  have hb : 41 ≤ ones (u.take 1028) := le_trans (by decide) hl
  exact (congrArg (headResidue 41) (List.take_append_drop 1028 u)).symm.trans
    ((headResidue_append_low hb (u.drop 1028)).trans he)

theorem frameWords_parts (hl : 1028 ≤ H) (hh : H < 4088) (hw : w ∈ frameWords P H) :
    w.take H ∈ frameHeads P H (ones (w.take H)) ∧
      w.drop H ∈ frameSuffixes H (ones (w.take H)) := by
  rw [mem_frameWords, mem_nativeInitial] at hw
  obtain ⟨⟨hu, hd, he, ht, hP⟩, hb⟩ := hw
  have hi : H ≤ w.length := by omega
  have hn : w.drop H ≠ [] := by
    intro hz
    have hj := congrArg List.length hz
    rw [List.length_drop, List.length_nil] at hj
    omega
  rw [mem_frameHeads, mem_frameSuffixes, List.length_take, min_eq_left hi, List.take_take,
    min_eq_left hl, ← ones_append, List.take_append_drop, List.length_drop,
    Nat.add_sub_of_le hi]
  have hv := List.getLast?_append_of_ne_nil (w.take H) hn
  rw [List.take_append_drop] at hv
  exact ⟨⟨rfl, rfl, hP, hb⟩, hd, hv.symm.trans he, ht, hu⟩

theorem frameWords_join (hl : 1028 ≤ H) (hu : u ∈ frameHeads P H i)
    (hv : v ∈ frameSuffixes H i) :
    u ++ v ∈ frameWords P H ∧ ones ((u ++ v).take H) = i := by
  obtain ⟨hL, hd, ht, he⟩ := mem_frameHeads.mp hu
  obtain ⟨hD, hj, hs, hf⟩ := mem_frameSuffixes.mp hv
  have hn : v ≠ [] := by rintro rfl; simp at hj
  rw [mem_frameWords, mem_nativeInitial, List.length_append, hL,
    List.getLast?_append_of_ne_nil u hn, ones_append, hd,
    List.take_append_of_le_length (hl.trans_eq hL.symm), List.take_left' hL]
  exact ⟨⟨⟨hf, hD, hj, hs, ht⟩, he⟩, hd⟩

theorem frameWords_count (hp : NativePrep P) (hl : 1028 ≤ H) (hh : H < 4088)
    (hw : w ∈ frameWords P H) : ones (w.take H) ∈ frameCounts H := by
  obtain ⟨hu,hv⟩ := frameWords_parts hl hh hw
  obtain ⟨he, _, ht, _⟩ := mem_frameHeads.mp hu
  obtain ⟨_, hmin, hmax, _⟩ := hp _ ht
  have hones := congrArg ones (List.take_append_drop 1028 (w.take H))
  rw [ones_append] at hones
  have htlen := ones_le_length ((w.take H).drop 1028)
  rw [List.length_drop, he] at htlen
  obtain ⟨hs, hj, _⟩ := mem_frameSuffixes.mp hv
  have hpos : 1 ≤ ones (w.drop H) := by
    obtain ⟨z, hz⟩ := List.getLast?_eq_some_iff.mp hj
    rw [hz, ones_append]
    exact Nat.le_add_left 1 _
  rw [frameCounts, mem_Icc, le_min_iff]
  omega

theorem frame_sum {α : Type*} [AddCommMonoid α] (hp : NativePrep P)
    (hl : 1028 ≤ H) (hh : H < 4088) (f : BWord → α) :
    (∑ w ∈ frameWords P H, f w) = ∑ i ∈ frameCounts H,
      ∑ u ∈ frameHeads P H i, ∑ v ∈ frameSuffixes H i, f (u ++ v) := by
  rw [← sum_fiberwise_of_maps_to (s := frameWords P H) (g := fun w => ones (w.take H))
    (t := frameCounts H) fun _ hw => frameWords_count hp hl hh hw]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_product']
  refine sum_bij' (fun w _ => (w.take H, w.drop H)) (fun p _ => p.1 ++ p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hword, rfl⟩ := mem_filter.mp hw
    exact mem_product.mpr (frameWords_parts hl hh hword)
  · intro p h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    exact mem_filter.mpr (frameWords_join hl hu hv)
  · intro w _
    exact List.take_append_drop H w
  · intro p h
    have he := (mem_frameHeads.mp (mem_product.mp h).1).1
    rw [List.take_left' he, List.drop_left' he]
  · intro w _
    rw [List.take_append_drop]

noncomputable def headMass (P : Finset BWord) (θ : ℝ) (H i : ℕ) : ℝ :=
  θ * (nativeScale * bmass (frameHeads P H i))

theorem headMass_clock (hp : NativePrep P) (hl : 1028 ≤ H) (hh : H < 4088)
    (hm : 8.2 ≤ nativeScale * bmass (nativeInitial P)) :
    (∑ i ∈ frameCounts H, bmass (frameSuffixes H i) * headMass P (frameWeight P) H i) ≤
      8.2 := by
  apply le_trans _ (frameLaw_ceiling hp hm H)
  rw [frameLaw_mean hp, bmass, frame_sum hp hl hh, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  have he : (∑ u ∈ frameHeads P H i, ∑ v ∈ frameSuffixes H i,
      ((2 : ℝ) ^ (u ++ v).length)⁻¹) = bmass (frameHeads P H i) * bmass (frameSuffixes H i) := by
    simp only [bmass, List.length_append, pow_add, mul_inv, ← mul_sum, ← sum_mul]
  rw [he, headMass]
  ring

end CollatzLocal.Narrow
end

/-!
# The prepared mass and the offset loss

A fixed count at the preparation cut has total scaled mass at most
0.751 on the specified cylinder. There are 86 counts. Summing the
finite-suffix estimate bounds all deletions from the first preparation
to the last bit, including any deletions before the first band.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

attribute [local irreducible] nativeInitial frameWords frameLaw frameWeight

variable {P : Finset BWord}

theorem prep_mass_count (hp : NativePrep P) (i : ℕ) :
    nativeScale * bmass (P.filter fun w => ones w = i) ≤ 0.751 := by
  let A := P.filter fun w => ones w = i
  have hw (u : BWord) (hu : u ∈ A) :
      u.length = 1028 ∧ ones u = i ∧ 59 / 64 ≤ (boff u : ℝ) ∧
        (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79 := by
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    obtain ⟨hl, _, _, ht, hb, _⟩ := hp _ hu
    exact ⟨hl, he, ht.le, hb.trans (le_add_of_nonneg_right (by positivity))⟩
  have h := conditionalHead_cap (n := 41) (H := 1028) (d := i)
    (α := fun _ => 1) (by decide) (by decide) hw (fun _ _ => le_rfl) 0
  refine le_trans (le_of_eq ?_) h
  rw [conditionalHead, ZMod.val_zero, Nat.mul_zero, Nat.add_zero, bmass, mul_sum, mul_sum]
  refine sum_congr rfl fun w hm => ?_
  obtain ⟨hl, _, _, _, _, he⟩ := hp _ (mem_filter.mp hm).1
  rw [hl, ite_eq_left he, nativeScale]
  ring

theorem prep_mass (hp : NativePrep P) : nativeScale * bmass P ≤ 0.751 * 86 := by
  have hc (w : BWord) (hw : w ∈ P) : ones w ∈ Icc 434 519 :=
    mem_Icc.mpr ⟨(hp _ hw).2.1, (hp _ hw).2.2.1⟩
  rw [bmass, ← sum_fiberwise_of_maps_to (s := P) (g := ones) hc, mul_sum]
  refine le_trans (sum_le_sum fun i _ => prep_mass_count hp i) (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
  norm_num

theorem frame_loss (hp : NativePrep P) :
    nativeScale * bmass (nativeInitial P \ frameWords P 4223) ≤ 0.0000000004 := by
  refine native_offset_scaled (by unfold nativeScale; positivity) (prep_mass hp) ?_ ?_
  · intro w hw
    obtain ⟨hl, _, hd, _, hb, _⟩ := hp _ hw
    exact ⟨hl, hd, hb⟩
  · intro w hw
    rw [mem_sdiff] at hw
    obtain ⟨h, hbad⟩ := hw
    obtain ⟨hl, _, _, _, ht⟩ := (mem_nativeInitial (P := P) (w := w)).mp h
    rw [mem_frameWords] at hbad
    refine ⟨hl, ht, lt_of_not_ge fun he => hbad ⟨h, ?_⟩⟩
    rw [List.take_of_length_le hl]
    exact he

theorem frame_bounds (hp : NativePrep P) (hm : 8.2 ≤ nativeScale * bmass (nativeInitial P))
    (hc : ∀ x, proj 2003 (frameLaw P (frameWeight P) 4223) x ≤ 0.376 * 136)
    (he : FitsBands (frameLaw P (frameWeight P))) :
    NativeBandBounds cut600 (fun i => frameLaw P (frameWeight P) (selectBit i)) 45 := by
  refine select_from_cells (F := frameLaw P (frameWeight P)) ?_ ?_ ?_ hc he
  · intro i _ j hij _ x
    exact frameLaw_anti (θ := frameWeight P) P (frameWeight_bounds hm).1 hij x
  · exact frameLaw_lower (H := 4223) hp hm (frame_loss hp) le_rfl
  · exact frameLaw_ceiling hp hm (selectBit 0)

theorem select600_of_preparation {Good : ℕ → Prop} (hp : NativePrep P)
    (hm : 8.2 ≤ nativeScale * bmass (nativeInitial P))
    (hc : ∀ x, proj 2003 (frameLaw P (frameWeight P) 4223) x ≤ 0.376 * 136)
    (he : FitsBands (frameLaw P (frameWeight P)))
    (hgood : ∀ t : ℕ, t < 3 ^ 2400 → t % 3 ^ 41 = 23967703934892055739 →
      5.765 ≤ nativeScore (frameLaw P (frameWeight P) 4223) (upperFine t) → Good t) :
    ∃ C F : Finset ℕ, 138 * 3 ^ 559 ≤ 10000 * C.card ∧
      (∀ y ∈ C, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) ∧
      (∀ y ∈ C, 512 * #{v ∈ range (3 ^ 1800) | y + 3 ^ 600 * v ∉ F} ≤ 3 ^ 1800) ∧
      (∀ t ∈ F, t < 3 ^ 2400 ∧ Good t) := by
  exact select600_of_bands (frame_bounds hp hm hc he) hgood

end CollatzLocal.Narrow
end

/-!
# The count caps for the binary heads

Fixing the added bits determines how many ones the prepared head must have.
There is at most one such preparation count. The resulting cap uses
the exact probability of the allowed binomial interval.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option exponentiation.threshold 2500

attribute [local irreducible] frameHeads frameSuffixes frameWords nativeInitial

variable {H n i : ℕ} {P : Finset BWord}

theorem select_mass_nonneg (V : Finset BWord) : 0 ≤ bmass V := by
  unfold bmass
  positivity

def countBits (H i : ℕ) : Finset BWord :=
  (allWords (H - 1028)).filter fun v => 434 + ones v ≤ i ∧ i ≤ 519 + ones v

attribute [local irreducible] countBits

theorem countBits_mass (H i : ℕ) :
    bmass (countBits H i) =
      ∑ j ∈ range (H - 1028 + 1) with 434 + j ≤ i ∧ i ≤ 519 + j,
        (↑((H - 1028).choose j) : ℝ) / 2 ^ (H - 1028) := by
  let h := H - 1028
  let f (j : ℕ) : ℝ := if 434 + j ≤ i ∧ i ≤ 519 + j then ((2 : ℝ) ^ h)⁻¹ else 0
  have he : bmass (countBits H i) = ∑ w ∈ allWords h, f (ones w) := by
    rw [bmass, countBits, sum_filter]
    refine sum_congr rfl fun w hw => ?_
    rw [mem_allWords.mp hw]
  rw [he, Kraw.sum_words_count, sum_filter]
  simp only [h, f, div_eq_mul_inv, mul_ite, mul_zero]

theorem headMass_bound (hp : NativePrep P) (H i : ℕ) {θ : ℝ} (ht : θ ≤ 1) :
    headMass P θ H i ≤ 0.751 * bmass (countBits H i) := by
  let pieces (w : BWord) := (w.drop 1028, w.take 1028)
  let wt (v : BWord) := ((2 : ℝ) ^ v.length)⁻¹
  let cost (z : BWord × BWord) : ℝ :=
    if ones z.2 = i - ones z.1 then wt z.1 * (nativeScale * wt z.2) else 0
  have hinj : Function.Injective pieces := by
    intro u v h
    have := congrArg (fun p : BWord × BWord => p.2 ++ p.1) h
    simpa only [pieces, List.take_append_drop] using this
  have hcount (w : BWord) (hw : w ∈ frameHeads P H i) :
      ones (w.take 1028) + ones (w.drop 1028) = i := by
    rw [← ones_append, List.take_append_drop]
    exact (mem_frameHeads.mp hw).2.1
  have hs : (frameHeads P H i).image pieces ⊆ countBits H i ×ˢ P := by
    intro p h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨hl, _, hP, _⟩ := mem_frameHeads.mp hw
    obtain ⟨_, hmin, hmax, _⟩ := hp _ hP
    refine mem_product.mpr ⟨?_, hP⟩
    change w.drop 1028 ∈ countBits H i
    rw [countBits, mem_filter, mem_allWords, List.length_drop, hl]
    have := hcount w hw
    exact ⟨rfl, by omega⟩
  have hn : 0 ≤ nativeScale := by unfold nativeScale; positivity
  calc
    _ ≤ nativeScale * bmass (frameHeads P H i) :=
      mul_le_of_le_one_left (mul_nonneg hn (select_mass_nonneg _)) ht
    _ = ∑ p ∈ (frameHeads P H i).image pieces, cost p := by
      rw [sum_image hinj.injOn, bmass, mul_sum]
      refine sum_congr rfl fun w hw => ?_
      have h := hcount w hw
      have he : ones (w.take 1028) = i - ones (w.drop 1028) := by omega
      have hl := congrArg List.length (List.take_append_drop 1028 w)
      rw [List.length_append] at hl
      simp only [cost, pieces, ite_eq_left he, wt, ← hl, pow_add, mul_inv]
      ring
    _ ≤ ∑ p ∈ countBits H i ×ˢ P, cost p := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro p _ _
      unfold cost wt
      split <;> positivity
    _ ≤ _ := by
      rw [sum_product, bmass, mul_sum]
      refine sum_le_sum fun v _ => ?_
      have ht' := prep_mass_count hp (i - ones v)
      rw [bmass, sum_filter] at ht'
      have he := mul_le_mul_of_nonneg_left ht' (show 0 ≤ wt v by unfold wt; positivity)
      rw [mul_comm (0.751 : ℝ)]
      simpa only [cost, wt, mul_sum, mul_ite, mul_zero] using he

private theorem head_density_full (n H i : ℕ) (P : Finset BWord) (θ : ℝ)
    (x : ResidueGroup (n - 41)) :
    conditionalHead n H (frameHeads P H i) (fun _ => θ) x =
      (3 * 2 ^ 65 * θ) * headDensity n H (frameHeads P H i) i
        (↑(23967703934892055739 + 3 ^ 41 * x.val : ℕ)) := by
  have he : (frameHeads P H i).filter (fun w => ones w = i) = frameHeads P H i :=
    filter_true_of_mem fun _ h => (mem_frameHeads.mp h).2.1
  rw [conditionalHead, headDensity, he, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

noncomputable def selectHist (n p a H i : ℕ) (A : Finset BWord) (c : ℝ)
    (x : ResidueGroup n) : ℝ :=
  c * headDensity (n+p) H A i (↑(a + 3 ^ p * x.val : ℕ))

private theorem full_hist_cap (hp : NativePrep P) (hn : 41 ≤ n)
    (hH : 317 * n ≤ 200 * (H - 77)) (i : ℕ) {θ : ℝ} (hθ : θ ≤ 1)
    (u : ℕ) (hu : u < 3 ^ (n-41)) :
    (3 * 2 ^ 65 * θ) * headDensity n H (frameHeads P H i) i
      (↑(23967703934892055739 + 3 ^ 41 * u : ℕ)) ≤ 0.751 := by
  have hh := conditionalHead_cap (A := frameHeads P H i) (α := fun _ => θ)
    hn hH (fun _ hw => frameHeads_strip hp hw) (fun _ _ => hθ)
    (↑u : ResidueGroup (n-41))
  rw [head_density_full, ZMod.val_natCast_of_lt hu] at hh
  exact hh

private theorem density_restricted {p a : ℕ} {A : Finset BWord} (n H i : ℕ) (c : ℝ)
    (hc : ∀ w ∈ A, headResidue p w = ↑a) :
    residueAvg n (selectHist n p a H i A c) =
      3 ^ p * (c * residueAvg (n + p) (headDensity (n + p) H A i)) := by
  have hf (y : ResidueGroup (n + p)) (hy : c * headDensity (n + p) H A i y ≠ 0) :
      residueReduction (Nat.le_add_left p n) y = ↑a := select_density_support _ hc hy
  unfold selectHist
  rw [select_fiber_avg (fun y => c * headDensity (n + p) H A i y) hf, select_avg_scale]

private theorem density_energy {p a : ℕ} {A : Finset BWord} (n H i : ℕ) {c : ℝ}
    (hc : 0 ≤ c)
    (hb : ∀ u < 3 ^ (n+p-p), c * headDensity (n+p) H A i
      (↑(a + 3 ^ p * u : ℕ)) ≤ 0.751) :
    residueAvg n (fun x => selectHist n p a H i A c x ^ 2) ≤
      0.751 * residueAvg n (selectHist n p a H i A c) := by
  rw [← select_avg_scale]
  refine residueAvg_mono fun x => ?_
  rw [sq]
  have hx : x.val < 3 ^ (n+p-p) := by
    rw [Nat.add_sub_cancel]
    exact val_lt_three_pow x
  exact mul_le_mul_of_nonneg_right (hb x.val hx) (mul_nonneg hc (headDensity_nonneg ..))

noncomputable def frameHist (n H i : ℕ) (P : Finset BWord) (θ : ℝ) : ResidueGroup n → ℝ :=
  selectHist n 41 23967703934892055739 H i (frameHeads P H i) (3 * 2 ^ 65 * θ)

theorem conditional_mean (n H i : ℕ) (hp : NativePrep P) (θ : ℝ) :
    residueAvg n (frameHist n H i P θ) = headMass P θ H i := by
  have he : (frameHeads P H i).filter (fun w => ones w = i) = frameHeads P H i :=
    filter_true_of_mem fun _ h => (mem_frameHeads.mp h).2.1
  have hm : bmass (frameHeads P H i) = ((frameHeads P H i).card : ℝ) / 2 ^ H := by
    rw [bmass, sum_congr rfl (fun w hw => congrArg (fun j : ℕ => ((2 : ℝ) ^ j)⁻¹)
      (mem_frameHeads.mp hw).1), sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [frameHist, density_restricted (p := 41) (a := 23967703934892055739) n H i
    (3 * 2 ^ 65 * θ) (A := frameHeads P H i) (fun _ hw => frameHeads_residue hp hw),
    headDensity_mean, he, headMass, hm, nativeScale]
  ring

theorem conditional_energy (hp : NativePrep P)
    (hH : 317 * (n + 41) ≤ 200 * (H - 77))
    (hm : 8.2 ≤ nativeScale * bmass (nativeInitial P)) (i : ℕ) :
    residueAvg n (fun x => frameHist n H i P (frameWeight P) x ^ 2) ≤
      0.751 * headMass P (frameWeight P) H i := by
  have ht := frameWeight_bounds hm
  rw [← conditional_mean n H i hp]
  exact density_energy (p := 41) (a := 23967703934892055739)
    (A := frameHeads P H i) (c := 3 * 2 ^ 65 * frameWeight P) n H i
    (mul_nonneg (by positivity) ht.1)
    (full_hist_cap hp (Nat.le_add_left 41 n) hH i ht.2.1)

end CollatzLocal.Narrow
end

/-!
# Selection from scalar bounds for the residual clock transforms

All transform estimates in this file concern the residual law after
a fixed count. They do not depend on the prepared family or the
distribution of the low trits within that family.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option exponentiation.threshold 2500

attribute [local irreducible] frameHeads frameSuffixes frameWords nativeInitial countBits

variable {P : Finset BWord} {m n a H i : ℕ}

noncomputable def frameClock (H i : ℕ) : ResidueGroup (2400 - i) → ℝ :=
  selectClock (2400 - i) 356 (frameSuffixes H i)

theorem frameClock_depth {v : BWord} (hv : v ∈ frameSuffixes H i) :
    356 + ones v = 2400 - i := by
  have h := (mem_frameSuffixes.mp hv).1
  omega

theorem frameClock_mean (H i : ℕ) :
    residueAvg (2400 - i) (frameClock H i) = bmass (frameSuffixes H i) :=
  selectClock_mean (k := 356) (q := 2400-i) (V := frameSuffixes H i)
    fun _ hv => frameClock_depth hv

theorem frame_grouped (hp : NativePrep P) (hl : 1028 ≤ H) (hh : H < 4088) (θ : ℝ) :
    frameLaw P θ H =
      restrictNative (selectGrouped 2400 (frameCounts H) (frameHeads P H)
        (3 * 2 ^ 65 * θ) (frameClock H)) := by
  unfold frameLaw
  refine congrArg restrictNative ?_
  funext x
  rw [frame_sum hp hl hh, selectGrouped]
  refine sum_congr rfl fun j hj => ?_
  rw [headLaw, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have h := (mem_frameHeads.mp hu).2.1
  rw [h]
  unfold frameClock selectClock
  rw [bT_sum u (frameSuffixes H j) (fun v => bT (2400 - j) 356 v (refDensity 356)), mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hd := frameClock_depth hv
  have hq : 2400 = (2400 - j) + ones u := by
    have := (mem_frameSuffixes.mp hv).1
    omega
  rw [select_append u v hd.symm hq]

/-- The conductor a here includes the 41 fixed trits. -/
def ClockPrice (H i a : ℕ) (z : ℝ) : Prop :=
  (a ≤ i → bmass (frameSuffixes H i) ≤ z) ∧
    (i < a → ∀ x : ResidueGroup (2400 - i), IsUnit x →
      ‖lawFT (frameClock H i) (3 ^ (2400 - a) * x)‖ ≤ z)

theorem clockPrice_trivial (H i a : ℕ) :
    ClockPrice H i a (bmass (frameSuffixes H i)) :=
  ⟨fun _ => le_rfl, fun _ x _ => selectClock_cap (k := 356) (V := frameSuffixes H i)
    (fun _ h => frameClock_depth h) (3 ^ (2400-a) * x)⟩

private theorem frame_after_shift {p : ℕ} {ξ : ResidueGroup a}
    (ha : 0 < a) (hq : a + p ≤ 2400) (hξ : IsUnit ξ)
    {z : ℝ} (hp : ClockPrice H i (a + p) z) :
    ‖afterHead 2400 H (frameClock H)
      (3 ^ (2400 - (a + p)) * (ξ.val : ResidueGroup 2400)) i‖ ≤ z := by
  let η : ResidueGroup (a + p) := ↑ξ.val
  have he : η.val = ξ.val := ZMod.val_natCast_of_lt
    ((val_lt_three_pow ξ).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a p)))
  have hu : IsUnit η := by
    rw [← isResidueUnit_iff_isUnit (by omega : 1 ≤ a + p), isResidueUnit_iff, he]
    exact isResidueUnit_iff.mp ((isResidueUnit_iff_isUnit ha ξ).mpr hξ)
  have h0 (hi : a + p ≤ i) : |residueAvg (2400 - i) (frameClock H i)| ≤ z := by
    rw [frameClock_mean, abs_of_nonneg (select_mass_nonneg _)]
    exact hp.1 hi
  have hc := select_after_bound (by omega : 0 < a + p) hq hu (frameClock H) H h0 hp.2
  rw [he] at hc
  exact hc

theorem frame_after {ξ : ResidueGroup a} (ha : 0 < a) (hq : a ≤ 2359)
    (hξ : IsUnit ξ) {z : ℝ} (hp : ClockPrice H i (a + 41) z) :
    ‖afterHead 2400 H (frameClock H)
      (3 ^ (2359 - a) * (ξ.val : ResidueGroup 2400)) i‖ ≤ z := by
  simpa only [show 2400 - (a + 41) = 2359 - a by omega] using
    frame_after_shift (p := 41) ha (by omega) hξ hp

theorem frame_amplitude (hp : NativePrep P) (hl : 1028 ≤ H) (hh : H < 4088)
    (ha : 0 < a) (han : a ≤ n) (hn : n ≤ 2359) {ξ : ResidueGroup a} (hξ : IsUnit ξ)
    (θ : ℝ) {z : ℕ → ℝ} (hz : ∀ i ∈ frameCounts H, ClockPrice H i (a + 41) (z i)) :
    errorAmp (frameLaw P θ H) (3 ^ (2359 - a) * (ξ.val : ResidueGroup 2359)) ≤
      ∑ i ∈ frameCounts H, z i *
        errorAmp (D := n) (frameHist n H i P θ)
          (3 ^ (n - a) * (ξ.val : ResidueGroup n)) := by
  have hi (j : ℕ) (hj : j ∈ frameCounts H) : j ≤ 2359 + 41 :=
    ((mem_Icc.mp hj).2.trans (min_le_left _ _)).trans (by decide)
  have hv (j : ℕ) (hj : j ∈ frameCounts H) (w : BWord) (hw : w ∈ frameHeads P H j) :
      w.length = H ∧ ones w = j ∧ 41 ≤ ones w ∧
        headResidue 41 w = ↑(23967703934892055739 : ℕ) := by
    obtain ⟨hlw,hd,_,_⟩ := mem_frameHeads.mp hw
    exact ⟨hlw, hd, (le_trans (by decide : 41 ≤ 434) (mem_Icc.mp hj).1).trans_eq hd.symm,
      frameHeads_residue hp hw⟩
  rw [frame_grouped hp hl hh]
  refine (select_shifted_amp (p := 41) (r := 23967703934892055739) han hn
    (frameCounts H) (frameHeads P H) (3 * 2 ^ 65 * θ)
    (frameClock H) z ξ hi hv (fun j hj => frame_after ha (han.trans hn) hξ (hz j hj))).trans_eq ?_
  refine sum_congr rfl fun j _ => ?_
  rfl

/-- Each scalar majorant has one price on the whole conductor band. -/
def BandPrices (H m n : ℕ) (B : ℝ) : Prop :=
  ∃ (L : ℝ) (z b A c : ℕ → ℝ), 0 ≤ L ∧
    (∀ i ∈ frameCounts H, 0 ≤ z i ∧
      (∀ a, m < a → a ≤ n → ClockPrice H i (a + 41) (z i)) ∧
      bmass (countBits H i) ≤ b i ∧ 0.751 * z i * √(b i) ≤ A i ∧
      0 ≤ c i ∧ c i ≤ L * (0.751 * bmass (frameSuffixes H i) * b i)) ∧
    L * 8.2 + ∑ i ∈ frameCounts H, headDual (A i) (c i) ≤ B

def Prices600 : Prop :=
  ∀ j < 45, BandPrices (selectBit j) (cut600 j) (cut600 (j + 1)) (budget600 j)

theorem fitsBands_of_prices (hp : NativePrep P)
    (hm : 8.2 ≤ nativeScale * bmass (nativeInitial P)) (ht : Prices600) :
    FitsBands (frameLaw P (frameWeight P)) := by
  intro j hj
  obtain ⟨hl, hh, hlen, hmn, hn, _⟩ := selectBit_before j hj
  obtain ⟨L,z,b,A,c,hL,hs,hb⟩ := ht j hj
  have hd : HeadDualData (frameCounts (selectBit j)) z (headMass P (frameWeight P) (selectBit j))
      b
      (fun i => bmass (frameSuffixes (selectBit j) i)) A c L := by
    refine ⟨hL, fun i hi => (hs i hi).1, ?_, ?_,
      fun i hi => (headMass_bound hp _ i (frameWeight_bounds hm).2.1).trans
        (mul_le_mul_of_nonneg_left (hs i hi).2.2.1 (by norm_num)),
      headMass_clock hp hl hh hm, fun i hi => (hs i hi).2.2.2.1,
      fun i hi => (hs i hi).2.2.2.2⟩
    · intro i _
      exact mul_nonneg (frameWeight_bounds hm).1
        (mul_nonneg (by unfold nativeScale; positivity) (select_mass_nonneg _))
    · intro i hi
      exact le_trans (select_mass_nonneg _) (hs i hi).2.2.1
  exact select_dual_fourier hmn hn (frameLaw P (frameWeight P) (selectBit j))
    (fun i => frameHist (cut600 (j + 1)) (selectBit j) i P (frameWeight P)) hd hb
    (fun i _ => conditional_energy hp hlen hm i)
    (fun a ha han _ hξ => frame_amplitude hp hl hh (by omega) han hn hξ _
      (fun i hi => (hs i hi).2.1 a ha han))

end CollatzLocal.Narrow
end

/-!
# Residual frequency targets for the native entrance

The only transforms that require cancellation are those for which the
allowed amplitude is smaller than the entire probability of the time
window. The multiplier, individual charges and band sums are fixed.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option exponentiation.threshold 2500
attribute [local irreducible] nativeInitial frameWords frameHeads frameSuffixes countBits

noncomputable def rateLimit (j i : ℕ) : ℝ :=
  (chargeLine j).limit i (bmass (countBits (selectBit j) i))
    (bmass (frameSuffixes (selectBit j) i))

/-- The group for a suffix of count i has 2400 - i digits. An original
conductor a + 41 therefore has residual depth a + 41 - i. -/
def ResidualRates600 : Prop :=
  ∀ j < 45, ∀ i ∈ frameCounts (selectBit j),
    rateLimit j i < bmass (frameSuffixes (selectBit j) i) →
    ∀ a, cut600 j < a → a ≤ cut600 (j + 1) → i < a + 41 ∧
      ∀ x : ResidueGroup (2400 - i), IsUnit x →
        ‖lawFT (frameClock (selectBit j) i) (3 ^ (2400 - (a + 41)) * x)‖ ≤ rateLimit j i

theorem prices600_of_rates (h : ResidualRates600) : Prices600 := by
  intro j hj
  let H := selectBit j
  let b (i : ℕ) := bmass (countBits H i)
  let p (i : ℕ) := bmass (frameSuffixes H i)
  let L := (chargeLine j).slope
  have hl : 0 ≤ L := by unfold L ChargeLine.slope; positivity
  have hb (i : ℕ) : 0 ≤ b i := select_mass_nonneg _
  have hp (i : ℕ) : 0 ≤ p i := select_mass_nonneg _
  refine ⟨L, rateLimit j, b, fun i => 0.751 * rateLimit j i * √(b i),
    fun i => L * (0.751 * p i * b i), hl, ?_, ?_⟩
  · intro i hi
    refine ⟨chargeLine_limit_nonneg _ i _ (hp i), ?_, le_rfl, le_rfl,
      mul_nonneg hl (mul_nonneg (mul_nonneg (by norm_num) (hp i)) (hb i)), le_rfl⟩
    intro a h₁ h₂
    rcases lt_or_ge (rateLimit j i) (p i) with ht | ht
    · obtain ⟨h₀,hx⟩ := h j hj i hi ht a h₁ h₂
      exact ⟨fun hle => False.elim ((not_le.mpr h₀) hle), fun _ => hx⟩
    · exact ⟨fun _ => ht, fun h₀ x hx =>
        ((clockPrice_trivial H i (a + 41)).2 h₀ x hx).trans ht⟩
  · refine le_trans (add_le_add le_rfl ?_) (select_count_total hj)
    exact sum_le_sum fun i _ => chargeLine_cost hj i (hb i) (hp i)

theorem select600_of_rates {P : Finset BWord} {Good : ℕ → Prop}
    (hp : NativePrep P) (hm : 8.2 ≤ nativeScale * bmass (nativeInitial P))
    (hc : ∀ x, proj 2003 (frameLaw P (frameWeight P) 4223) x ≤ 0.376 * 136)
    (hr : ResidualRates600)
    (hgood : ∀ t : ℕ, t < 3 ^ 2400 → t % 3 ^ 41 = 23967703934892055739 →
      5.765 ≤ nativeScore (frameLaw P (frameWeight P) 4223) (upperFine t) → Good t) :
    ∃ C F : Finset ℕ, 138 * 3 ^ 559 ≤ 10000 * C.card ∧
      (∀ y ∈ C, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) ∧
      (∀ y ∈ C, 512 * #{v ∈ range (3 ^ 1800) | y + 3 ^ 600 * v ∉ F} ≤ 3 ^ 1800) ∧
      (∀ t ∈ F, t < 3 ^ 2400 ∧ Good t) :=
  select600_of_preparation hp hm hc (fitsBands_of_prices hp hm (prices600_of_rates hr)) hgood

end CollatzLocal.Narrow
end
