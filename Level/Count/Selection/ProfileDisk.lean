module

public import Level.Count.Selection.ProfileFlow
public import Level.Count.Selection.ProfileInterval
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Level.Count.Selection.ProfileCDF
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Heat extensions of finite tails

An address with fiber density p contributes the indicator of a lower
half-line ending at quantile p. At positive variance its heat extension
is a normal probability. Empty and full fibers contribute constants.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.Disk

noncomputable section
open Set

structure Heat (A D K : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) (Ioo (-1) 1 ×ˢ univ)
  space : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x, HasDerivAt (A s) (D s x) x
  second : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x, HasDerivAt (D s) (K s x) x
  along : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x u,
    let y := x + s * u
    HasDerivAt (fun t => A t (x + t * u)) (u * D s y - s * K s y) s

def Caloric (A : ℝ → ℝ → ℝ) : Prop := ∃ D K, Heat A D K

variable {A B : ℝ → ℝ → ℝ} {α : Type*}

theorem Caloric.const (a : ℝ) : Caloric (fun _ _ => a) := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, continuousOn_const, ?_, ?_, ?_⟩
  · exact fun _ _ x => hasDerivAt_const x a
  · exact fun _ _ x => hasDerivAt_const x 0
  intro s _ x u
  simpa only [mul_zero, sub_zero] using hasDerivAt_const s a

theorem Caloric.add (h : Caloric A) (g : Caloric B) :
    Caloric (fun s x => A s x + B s x) := by
  obtain ⟨D,K,h⟩ := h
  obtain ⟨E,L,g⟩ := g
  refine ⟨fun s x => D s x + E s x, fun s x => K s x + L s x, h.cont.add g.cont,
    fun s hs x => (h.space s hs x).add (g.space s hs x),
    fun s hs x => (h.second s hs x).add (g.second s hs x), ?_⟩
  intro s hs x u
  convert! (h.along s hs x u).add (g.along s hs x u) using 1
  ring

theorem Caloric.mul (h : Caloric A) (a : ℝ) : Caloric (fun s x => a * A s x) := by
  obtain ⟨D,K,h⟩ := h
  refine ⟨fun s x => a * D s x, fun s x => a * K s x, continuousOn_const.mul h.cont,
    fun s hs x => (h.space s hs x).const_mul a,
    fun s hs x => (h.second s hs x).const_mul a, ?_⟩
  intro s hs x u
  convert! (h.along s hs x u).const_mul a using 1
  ring

theorem Caloric.sum (S : Finset α) {f : α → ℝ → ℝ → ℝ}
    (h : ∀ i ∈ S, Caloric (f i)) :
    Caloric (fun s x => ∑ i ∈ S, f i s x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Caloric.const 0
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

def noise (s : ℝ) := Real.sqrt (1 - s ^ 2)

theorem variance_pos {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - s ^ 2 := by
  nlinarith [hs.1, hs.2]

theorem noise_pos {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : 0 < noise s :=
  Real.sqrt_pos.mpr (variance_pos hs)

theorem noise_deriv {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt noise (-s / noise s) s := by
  have h : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s := by
    convert! ((hasDerivAt_id' s).fun_pow 2).const_sub 1 using 1
    norm_num
  convert! h.sqrt (variance_pos hs).ne' using 1
  unfold noise
  ring

theorem halfline (z : ℝ) : Caloric (fun s x => cdf ((z - x) / noise s)) := by
  let t (s x : ℝ) := (z - x) / noise s
  have ht (s x : ℝ) : HasDerivAt (t s) (-1 / noise s) x :=
    ((hasDerivAt_id' x).const_sub z).div_const _
  refine ⟨fun s x => -pdf (t s x) / noise s,
    fun s x => -t s x * pdf (t s x) / noise s ^ 2, ?_, ?_, ?_, ?_⟩
  · apply cdf_continuous.comp_continuousOn'
    exact ContinuousOn.div (by fun_prop) (by unfold noise; fun_prop)
      (fun _ h => (noise_pos h.1).ne')
  · intro s _ x
    convert! (cdf_deriv _).comp x (ht s x) using 1
    ring
  · intro s hs x
    have hn := noise_pos hs
    convert! (((pdf_deriv _).comp x (ht s x)).neg.div_const (noise s)) using 1
    field_simp
  intro s hs x u
  have hn := noise_pos hs
  have hx : HasDerivAt (fun r => z - (x + r * u)) (-u) s := by
    simpa using (((hasDerivAt_id' s).mul_const u).const_add x).const_sub z
  have hd := hx.fun_div (noise_deriv hs) hn.ne'
  convert! (cdf_deriv _).comp s hd using 1
  unfold t
  field_simp

def atom (p s x : ℝ) :=
  if 0 < p ∧ p < 1 then cdf ((quantile p - x) / noise s) else p

theorem atom_caloric (p : ℝ) : Caloric (atom p) := by
  change Caloric (fun s x => atom p s x)
  by_cases h : 0 < p ∧ p < 1
  · simpa only [atom, ite_eq_left h] using halfline (quantile p)
  simpa only [atom, ite_eq_right h] using Caloric.const p

theorem atom_mem {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (s x : ℝ) :
    atom p s x ∈ Icc (0 : ℝ) 1 := by
  unfold atom
  split
  · exact Ioo_subset_Icc_self (cdf_mem _)
  exact hp

theorem atom_zero (p : ℝ) : atom p 0 0 = p := by
  unfold atom
  split
  · rename_i h
    simpa [noise] using cdf_quantile h
  rfl

def avg (S : Finset α) (p : α → ℝ) := (∑ i ∈ S, p i) / S.card

def blend (a b p : ℝ) := a + (b - a) * p

def smooth (S : Finset α) (p : α → ℝ) (a b s x : ℝ) :=
  blend a b (avg S fun i => atom (p i) s x)

theorem smooth_caloric (S : Finset α) (p : α → ℝ) (a b : ℝ) :
    Caloric (smooth S p a b) := by
  have h := Caloric.sum S (f := fun i => atom (p i)) (fun i _ => atom_caloric (p i))
  have h' := (Caloric.const a).add ((h.mul (S.card : ℝ)⁻¹).mul (b-a))
  change Caloric (fun s x => a + (b-a) * ((∑ i ∈ S, atom (p i) s x) / S.card))
  simpa only [inv_mul_eq_div] using h'

theorem smooth_zero (S : Finset α) (p : α → ℝ) (a b : ℝ) :
    smooth S p a b 0 0 = blend a b (avg S p) := by simp only [smooth, atom_zero]

theorem avg_mem {S : Finset α} (hs : S.Nonempty) {p : α → ℝ}
    (hp : ∀ i ∈ S, p i ∈ Icc (0 : ℝ) 1) : avg S p ∈ Icc (0 : ℝ) 1 := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  refine ⟨div_nonneg (Finset.sum_nonneg fun i hi => (hp i hi).1) hn.le, (div_le_one hn).mpr ?_⟩
  have he : (∑ i ∈ S, p i) ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i hi => (hp i hi).2
  simpa using he

theorem blend_mem {p a b : ℝ} (hab : a ≤ b) (hp : p ∈ Icc (0 : ℝ) 1) :
    blend a b p ∈ Icc a b := by
  unfold blend
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hab) hp.1]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hab) hp.2]

theorem smooth_mem {S : Finset α} (hs : S.Nonempty) {p : α → ℝ}
    (hp : ∀ i ∈ S, p i ∈ Icc (0 : ℝ) 1) {a b : ℝ} (hab : a ≤ b) (s x : ℝ) :
    smooth S p a b s x ∈ Icc a b :=
  blend_mem hab (avg_mem hs (fun i hi => atom_mem (hp i hi) s x))

/-! ## Approximation by threshold counts -/

open Filter

variable {S : Finset α} {p q : α → ℝ}
  {a b δ η R s x : ℝ}

def hit (t x : ℝ) := if cdf x ≤ t then (1 : ℝ) else 0

def tail (S : Finset α) (p : α → ℝ) (x : ℝ) := avg S (fun i => hit (p i) x)

theorem tail_eq (S : Finset α) (p : α → ℝ) (x : ℝ) :
    tail S p x = ((S.filter fun i => cdf x ≤ p i).card : ℝ) / S.card := by
  simp only [tail, avg, hit, Finset.sum_boole]

theorem tail_mem (hS : S.Nonempty) (p : α → ℝ) (x : ℝ) :
    tail S p x ∈ Icc (0 : ℝ) 1 := by
  refine avg_mem hS fun _ _ => ?_
  unfold hit
  split <;> simp

theorem tail_anti (S : Finset α) (p : α → ℝ) : Antitone (tail S p) := by
  intro x y hxy
  rw [tail_eq, tail_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,(cdf_strict.monotone hxy).trans h⟩

private theorem avg_add (hS : S.Nonempty) (hpq : ∀ i ∈ S, p i ≤ q i + η) :
    avg S p ≤ avg S q + η := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have h := Finset.sum_le_sum hpq
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
  unfold avg
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne', mul_comm η]
  exact h

private theorem atom_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hδ : 0 ≤ δ) (hR : cdf (-R) ≤ η)
    (he : R * noise s ≤ δ ∨ R * noise s ≤ |quantile t - x|) :
    atom t s x ≤ hit t (x-δ) + η ∧ hit t (x+δ) ≤ atom t s x + η := by
  have hη := (cdf_pos _).trans_le hR
  rcases ht.1.eq_or_lt with ha|ha
  · subst t
    simp [hit, atom, (cdf_pos (x-δ)).not_ge, (cdf_pos (x+δ)).not_ge, hη.le]
  rcases ht.2.eq_or_lt with hb|hb
  · subst t
    simp [hit, atom, (cdf_lt_one (x-δ)).le, (cdf_lt_one (x+δ)).le, hη.le]
  have hq := cdf_quantile (show t ∈ Ioo (0 : ℝ) 1 from ⟨ha,hb⟩)
  have hn := noise_pos hs
  rw [atom, ite_eq_left (show 0 < t ∧ t < 1 from ⟨ha,hb⟩)]
  constructor
  · unfold hit
    split
    · linarith [cdf_lt_one ((quantile t - x) / noise s)]
    rename_i h
    have hx : quantile t < x - δ := cdf_strict.lt_iff_lt.mp (hq.trans_lt (lt_of_not_ge h))
    rw [zero_add]
    apply le_trans _ hR
    apply cdf_strict.monotone
    rw [div_le_iff₀ hn]
    rcases he with he|he
    · linarith
    rw [abs_of_neg (by linarith : quantile t - x < 0)] at he
    linarith
  unfold hit
  split
  · rename_i h
    have hx : x + δ ≤ quantile t := cdf_strict.le_iff_le.mp (h.trans_eq hq.symm)
    have hr : R ≤ (quantile t - x) / noise s := by
      rw [le_div_iff₀ hn]
      rcases he with he|he
      · linarith
      rwa [abs_of_nonneg (by linarith : 0 ≤ quantile t - x)] at he
    rw [cdf_neg] at hR
    linarith [cdf_strict.monotone hr]
  exact add_nonneg (cdf_pos _).le hη.le

/-- The shift of the two threshold evaluations is allowed to be smaller
than the smoothing width when the point is in a far tail. -/
theorem bounds (hS : S.Nonempty) (hp : ∀ i ∈ S, p i ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hδ : 0 ≤ δ) (hR : cdf (-R) ≤ η)
    (he : ∀ i ∈ S, R * noise s ≤ δ ∨ R * noise s ≤ |quantile (p i) - x|) :
    avg S (fun i => atom (p i) s x) ≤ tail S p (x-δ) + η ∧
      tail S p (x+δ) ≤ avg S (fun i => atom (p i) s x) + η :=
  ⟨avg_add hS fun i hi => (atom_bounds (hp i hi) hs hδ hR (he i hi)).1,
   avg_add hS fun i hi => (atom_bounds (hp i hi) hs hδ hR (he i hi)).2⟩

theorem noise_le_one (s : ℝ) : noise s ≤ 1 := by
  unfold noise
  exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg s))

theorem terminal {δ R : ℝ} (hδ : 0 < δ) :
    ∃ S ∈ Ioo (0 : ℝ) 1, R * noise S ≤ δ := by
  have h : Continuous (fun s => R * noise s) := by unfold noise; fun_prop
  have ht : ∀ᶠ s in nhdsWithin (1 : ℝ) (Iio 1), R * noise s < δ := by
    have hz : R * noise 1 < δ := by simpa [noise] using hδ
    exact Eventually.filter_mono nhdsWithin_le_nhds (h.continuousAt.eventually (gt_mem_nhds hz))
  obtain ⟨s,hs,he⟩ := ((show ∀ᶠ s in nhdsWithin (1 : ℝ) (Iio 1), s ∈ Ioo 0 1 from
    Ioo_mem_nhdsLT zero_lt_one).and ht).exists
  exact ⟨s,hs,he.le⟩

theorem tail_cutoff {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, 0 < R ∧ cdf (-R) ≤ η := by
  obtain ⟨t,ht,h⟩ := ((eventually_lt_atBot (0 : ℝ)).and
    (cdf_atBot.eventually (gt_mem_nhds hη))).exists
  exact ⟨-t,neg_pos.mpr ht,by rw [neg_neg]; exact h.le⟩

end
end CollatzLocal.Narrow.Gauss.Disk
end

/-!
# Quantile comparison for finite histograms

The threshold proportions of the output dominate all the translated
input proportions in a disk. We pass to heat extensions and compare at
the origin. Shrinking both axes by a small amount handles discontinuities
of the original histograms.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.Disk

noncomputable section
open Set Filter
open scoped Topology

private theorem quantile_chain {f : ℝ → ℝ} {x d : ℝ}
    (hp : f x ∈ Ioo (0 : ℝ) 1) (hd : HasDerivAt f d x) :
    HasDerivAt (fun y => quantile (f y)) (d / iso (f x)) x := by
  rw [← inv_mul_eq_div]
  exact (quantile_deriv hp).comp x hd

theorem Caloric.quantile_flow {A : ℝ → ℝ → ℝ} (h : Caloric A)
    (hp : ∀ s x, A s x ∈ Ioo (0 : ℝ) 1) :
    ∃ D K, Flow (fun s x => quantile (A s x)) D K := by
  obtain ⟨D,K,h⟩ := h
  let d (s x : ℝ) := D s x / iso (A s x)
  let k (s x : ℝ) := K s x / iso (A s x) + quantile (A s x) * d s x ^ 2
  refine ⟨d,k,?_,fun s hs x => quantile_chain (hp s x) (h.space s hs x),?_,?_⟩
  · have hc : ContinuousOn quantile (Ioo (0 : ℝ) 1) :=
      fun t ht => (quantile_continuousAt ht).continuousWithinAt
    exact hc.comp' h.cont (fun _ _ => hp _ _)
  · intro s hs x
    have h₁ := (iso_deriv (hp s x)).comp x (h.space s hs x)
    have h₂ := iso_pos (A s x)
    convert! (h.second s hs x).fun_div h₁ h₂.ne' using 1
    dsimp only [k,d,Function.comp_apply]
    field_simp <;> ring
  intro s hs x u
  convert! quantile_chain (f := fun t => A t (x + t*u)) (x := s)
    (hp s (x + s*u)) (h.along s hs x u) using 1
  dsimp only [k,d]
  ring

variable {α : Type*} {S : Finset α} {p q : α → ℝ}
  {c r u v a b δ η ε : ℝ}

/-- A horizontal shift u translates the threshold. A vertical shift v
expands the fraction at and above the threshold. -/
def Dominates (S : Finset α) (p q : α → ℝ) (c : ℝ) : Prop :=
  ∀ (x u v : ℝ), 0 ≤ u → 0 ≤ v → u ^ 2 + v ^ 2 ≤ c ^ 2 →
    shift v (tail S p x) ≤ tail S q (x + u)

private theorem blend_gain {t w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hη : 0 ≤ η) (h : t ≤ w + η) : blend a b t ≤ blend a b w + η := by
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab),
    mul_le_of_le_one_left hη (show b-a ≤ 1 by linarith)]

private theorem blend_shift {t w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hv : max v 0 ≤ c) (h : shift (max v 0) t ≤ w) :
    shift v (blend a b t) ≤ blend (shift c a) (shift c b) w := by
  let d := max v 0
  have h₀ : 0 ≤ d := le_max_right _ _
  have h₁ := shift_mono d ⟨ha.le,hab.trans hb.le⟩ ⟨ha.le.trans hab,hb.le⟩ hab
  calc
    _ ≤ shift d (blend a b t) := shift_le (le_max_left _ _) _
    _ ≤ blend (shift d a) (shift d b) (shift d t) :=
      by simpa only [blend, mul_comm (shift d t)] using shift_interval h₀ ha.le hab hb.le ht
    _ ≤ blend (shift d a) (shift d b) w := by
      unfold blend
      exact add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h₁)) _
    _ ≤ _ := by
      unfold blend
      linarith only [mul_le_mul_of_nonneg_left (shift_le hv a) (sub_nonneg.mpr hw.2),
        mul_le_mul_of_nonneg_left (shift_le hv b) hw.1]

private theorem quantile_control (ha : 0 < a) (hb : b < 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      x ≤ y + η → quantile x ≤ quantile y + ε := by
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have hc : ContinuousOn quantile (Icc a b) :=
    fun _ h => (quantile_continuousAt (hsub h)).continuousWithinAt
  obtain ⟨η,hη,hh⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨η,hη,?_⟩
  intro x hx y hy h
  rcases le_total x y with he|he
  · exact (quantile_strict.monotoneOn (hsub hx) (hsub hy) he).trans (le_add_of_nonneg_right hε.le)
  have hxy : dist x y ≤ η := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr he)]; linarith
  have hq := hh x hx y hy hxy
  rw [Real.dist_eq] at hq
  linarith only [(abs_le.mp hq).2]

private theorem direction {s : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hc : r + 2 * δ = c) (hs : s ∈ Icc (0 : ℝ) 1) (huv : u ^ 2 + v ^ 2 ≤ r ^ 2) :
    max (s*u + 2*δ) 0 ^ 2 + max v 0 ^ 2 ≤ c ^ 2 ∧ max v 0 ≤ c ∧ |s*u| ≤ r := by
  have hs₁ : (s*u)^2 ≤ u^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hs.1,hs.2])
  have hx : |s*u| ≤ r := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg v]
  have hv : max v 0 ≤ c := max_le (by nlinarith [sq_nonneg u]) (by linarith)
  have hsq (t : ℝ) : max t 0 ^ 2 ≤ t ^ 2 := by
    rcases le_total t 0 with h|h
    · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_left h]
  refine ⟨(add_le_add (hsq _) (hsq _)).trans ?_, hv, hx⟩
  rw [← hc]
  linarith only [huv, hs₁, mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hδ]

private theorem Dominates.translated (hd : Dominates S p q c) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hc : r + 2 * δ = c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (huv : u ^ 2 + v ^ 2 ≤ r ^ 2) (x : ℝ) :
    shift (max v 0) (tail S p (x-δ)) ≤ tail S q (x + s*u + δ) := by
  have h₁ := (direction hr hδ hc hs huv).1
  apply (hd (x-δ) _ _ (le_max_right _ _) (le_max_right _ _) h₁).trans
  apply tail_anti
  linarith [le_max_left (s*u + 2*δ) 0]

private theorem outside {s x z y R M M₀ T : ℝ}
    (_hr : 0 ≤ r) (hR : 0 < R) (hM : M = M₀ + r + R)
    (hz : |z| ≤ M₀) (hy : |y| ≤ r) (hT : R * noise T ≤ δ)
    (hbd : s = T ∨ x = -M ∨ x = M) :
    R * noise s ≤ δ ∨ R * noise s ≤ |z - (x + y)| := by
  have hn := mul_le_of_le_one_right hR.le (noise_le_one s)
  rcases hbd with rfl|hx|hx
  · exact .inl hT
  · right
    exact hn.trans (le_trans (by linarith [(abs_le.mp hz).1, (abs_le.mp hy).2])
      (le_abs_self (z - (x+y))))
  right
  exact hn.trans (le_trans (by linarith [(abs_le.mp hz).2, (abs_le.mp hy).1])
    (neg_le_abs (z - (x+y))))

private theorem smooth_open (hS : S.Nonempty) (hp : ∀ i ∈ S, p i ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (s x : ℝ) :
    smooth S p a b s x ∈ Ioo (0 : ℝ) 1 :=
  let h := smooth_mem hS hp hab s x
  ⟨ha.trans_le h.1, h.2.trans_lt hb⟩

private theorem Dominates.clipped (hd : Dominates S p q c) (hS : S.Nonempty)
    (hp : ∀ i ∈ S, p i ∈ Icc (0 : ℝ) 1) (hq : ∀ i ∈ S, q i ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hr : 0 ≤ r) (hrc : r < c) (hε : 0 < ε) :
    0 ≤ quantile (blend (shift c a) (shift c b) (avg S q)) -
      quantile (blend a b (avg S p)) - r + 2 * ε := by
  let δ := (c-r)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hrc)
  have hstep : r + 2*δ = c := by unfold δ; ring
  have hc : 0 ≤ c := hr.trans hrc.le
  have ha' := ha.trans_le (le_shift hc a)
  have hb' : shift c b < 1 := by
    have hu := shift_strict c ⟨ha.le.trans hab,hb.le⟩ ⟨zero_le_one,le_rfl⟩ hb
    rwa [shift_one] at hu
  have hab' := shift_mono c ⟨ha.le,hab.trans hb.le⟩ ⟨ha.le.trans hab,hb.le⟩ hab
  have hlow : Icc a b ⊆ Icc a (shift c b) := Icc_subset_Icc le_rfl (le_shift hc b)
  have hhigh : Icc (shift c a) (shift c b) ⊆ Icc a (shift c b) :=
    Icc_subset_Icc (le_shift hc a) le_rfl
  let A := smooth S p a b
  let B := smooth S q (shift c a) (shift c b)
  obtain ⟨_,_,hA⟩ := (smooth_caloric S p a b).quantile_flow (smooth_open hS hp ha hab hb)
  obtain ⟨_,_,hB⟩ := (smooth_caloric S q (shift c a) (shift c b)).quantile_flow
    (smooth_open hS hq ha' hab' hb')
  obtain ⟨η,hη,hqctl⟩ := quantile_control ha hb' (half_pos hε)
  obtain ⟨R,hR,htail⟩ := tail_cutoff hη
  obtain ⟨T,hT,hRT⟩ := terminal (R := R) hδ
  let H (i : α) := max |quantile (p i)| |quantile (q i)|
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S H hS
  have hj' : 0 ≤ H j := (abs_nonneg _).trans (le_max_left _ _)
  let M := H j + r + R
  have hM : 0 < M := by unfold M; positivity
  have hh (s : ℝ) (hs : s ∈ Icc 0 T) (x u v : ℝ) (huv : u ^ 2 + v ^ 2 ≤ r ^ 2)
      (hbd : s = T ∨ x = -M ∨ x = M) :
      0 ≤ quantile (B s (x+s*u)) - quantile (A s x) - v + ε := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1,hs.2.trans hT.2.le⟩
    have hs'' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1],hs.2.trans_lt hT.2⟩
    obtain ⟨_,hv,hu⟩ := direction hr hδ.le hstep hs' huv
    have hpa := (bounds (x := x) hS hp hs'' hδ.le htail (fun i hi => by
      have hz : |quantile (p i)| ≤ H j := (le_max_left _ _).trans (hmax _ hi)
      simpa only [add_zero] using outside hr hR (show M = H j + r + R from rfl)
        hz (show |(0 : ℝ)| ≤ r by simpa using hr) hRT hbd)).1
    have hqb := (bounds (x := x+s*u) hS hq hs'' hδ.le htail (fun i hi =>
      outside hr hR (show M = H j + r + R from rfl)
        ((le_max_right _ _).trans (hmax i hi)) hu hRT hbd)).2
    let P := blend a b (tail S p (x-δ))
    let Q := blend (shift c a) (shift c b) (tail S q (x+s*u+δ))
    have ht₁ := tail_mem hS p (x-δ)
    have ht₂ := tail_mem hS q (x+s*u+δ)
    have hP : P ∈ Icc a (shift c b) := hlow (blend_mem hab ht₁)
    have hQ : Q ∈ Icc a (shift c b) := hhigh (blend_mem hab' ht₂)
    have haq := hqctl (A s x) (hlow (smooth_mem hS hp hab _ _)) P hP
      (blend_gain ha hab hb hη.le hpa)
    have hbq := hqctl Q hQ (B s (x+s*u)) (hhigh (smooth_mem hS hq hab' _ _))
      (blend_gain ha' hab' hb' hη.le hqb)
    have hPQ : shift v P ≤ Q := blend_shift ha hab hb ht₁ ht₂ hv
      (hd.translated hr hδ.le hstep hs' huv x)
    rw [shift_eq _ ⟨ha.trans_le hP.1,hP.2.trans_lt hb'⟩] at hPQ
    have hcomp : quantile P + v ≤ quantile Q := cdf_strict.le_iff_le.mp
      (hPQ.trans_eq (cdf_quantile ⟨ha.trans_le hQ.1,hQ.2.trans_lt hb'⟩).symm)
    linarith only [haq,hbq,hcomp]
  simpa only [smooth_zero] using hA.origin hB hr hM hT hε hh

private theorem Dominates.blended (hd : Dominates S p q c) (hS : S.Nonempty)
    (hp : ∀ i ∈ S, p i ∈ Icc (0 : ℝ) 1) (hq : ∀ i ∈ S, q i ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hc : 0 < c) :
    shift c (blend a b (avg S p)) ≤ blend (shift c a) (shift c b) (avg S q) := by
  let P := blend a b (avg S p)
  let Q := blend (shift c a) (shift c b) (avg S q)
  have hP : P ∈ Ioo (0 : ℝ) 1 := by
    have h := blend_mem hab (avg_mem hS hp)
    exact ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have hQ : Q ∈ Ioo (0 : ℝ) 1 := by
    have h₁ := shift_mono c ⟨ha.le,hab.trans hb.le⟩ ⟨ha.le.trans hab,hb.le⟩ hab
    have h₂ := blend_mem h₁ (avg_mem hS hq)
    have h₃ := shift_strict c ⟨ha.le.trans hab,hb.le⟩ ⟨zero_le_one,le_rfl⟩ hb
    rw [shift_one] at h₃
    exact ⟨(ha.trans_le (le_shift hc.le a)).trans_le h₂.1,h₂.2.trans_lt h₃⟩
  have he : quantile P + c ≤ quantile Q := by
    by_contra! hn
    have hr : max 0 (quantile Q - quantile P) < c := max_lt hc (by linarith)
    obtain ⟨r,h₁,h₂⟩ := exists_between hr
    obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₁
    let ε := (quantile P + r - quantile Q) / 4
    have hε : 0 < ε := by unfold ε; linarith
    have hh : 0 ≤ quantile Q - quantile P - r + 2*ε := hd.clipped hS hp hq ha hab hb h₃.le h₂ hε
    unfold ε at hh
    linarith
  change shift c P ≤ Q
  rw [shift_eq _ hP]
  exact (cdf_strict.monotone he).trans_eq (cdf_quantile hQ)

private theorem shift_tendsto {f : ℝ → ℝ} {t : ℝ} {l : Filter ℝ}
    (h : Tendsto f l (𝓝 t)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : ∀ᶠ x in l, f x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun x => shift c (f x)) l (𝓝 (shift c t)) :=
  (shift_continuous c _ ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h,hf⟩)

/-- The finite two-dimensional Gaussian enlargement inequality. -/
theorem Dominates.compare (hd : Dominates S p q c) (hS : S.Nonempty)
    (hp : ∀ i ∈ S, p i ∈ Icc (0 : ℝ) 1) (hq : ∀ i ∈ S, q i ∈ Icc (0 : ℝ) 1)
    (hc : 0 < c) : shift c (avg S p) ≤ avg S q := by
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 (1/2) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)
  have h₀ : Tendsto (fun a => a) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun a => 1 - a) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using h₀.const_sub 1
  have hp₁ : Tendsto (fun a => blend a (1-a) (avg S p)) (𝓝[>] (0 : ℝ)) (𝓝 (avg S p)) := by
    simpa only [blend,sub_zero,one_mul,zero_add] using
      h₀.add ((h₁.sub h₀).mul_const (avg S p))
  have hp₂ := shift_tendsto (c := c) hp₁ (avg_mem hS hp) (hpos.mono fun x hx => by
    have h := blend_mem (show x ≤ 1-x by linarith [hx.2]) (avg_mem hS hp)
    exact ⟨hx.1.le.trans h.1,h.2.trans (by linarith [hx.1])⟩)
  have ha := shift_tendsto (c := c) h₀ ⟨le_rfl,zero_le_one⟩
    (hpos.mono fun x hx => ⟨hx.1.le,by linarith [hx.2]⟩)
  have hb := shift_tendsto (c := c) h₁ ⟨zero_le_one,le_rfl⟩
    (hpos.mono fun x hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩)
  have hq₁ : Tendsto (fun a => blend (shift c a) (shift c (1-a)) (avg S q))
      (𝓝[>] (0 : ℝ)) (𝓝 (avg S q)) := by
    simpa only [blend,shift_zero,shift_one,sub_zero,one_mul,zero_add] using
      ha.add ((hb.sub ha).mul_const (avg S q))
  exact le_of_tendsto_of_tendsto hp₂ hq₁ (hpos.mono fun x hx =>
    hd.blended hS hp hq hx.1 (by linarith [hx.2]) (by linarith [hx.1]) hc)

end
end CollatzLocal.Narrow.Gauss.Disk
end
