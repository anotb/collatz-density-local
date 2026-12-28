module

public import ClockVisit
public import ResetMark

/-!
# An average over starting times for a monotone test

Clamp the test on the typical interval for the *total* wait, leaving
only a tail of mass at most 10⁻¹⁶. A preliminary wait averages this
clamped test without changing the range of its values. Centering the
range leaves a Fourier cost proportional to its width. Across distinct
starting times the widths sum to at most twice the interval radius.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock.Near

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked Active Smooth
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {s R u b : ℕ} {x : ResidueGroup s} {F G Q : ℕ → ℝ}

theorem avg_mono (hf : ForecastTest F) (hm : Monotone F) (b : ℕ) : Monotone (waitAvg b F) :=
  fun t z h => waitAvg_mono hf hf b t z (fun i => hm (Nat.add_le_add_right h i))

private theorem avg_const (b n : ℕ) (c : ℝ) : waitAvg b (fun _ => c) n = c := by
  rw [waitAvg, tsum_mul_right, (geometric_total b).tsum_eq, one_mul]

private theorem avg_sub (hf : ForecastTest F) (hg : ForecastTest G) (hq : ForecastTest Q)
    (h : ∀ i, F i - G i ≤ 1 - Q i) (b n : ℕ) :
    waitAvg b F n - waitAvg b G n ≤ 1 - waitAvg b Q n := by
  have ht := geometric_total b
  rw [waitAvg, waitAvg, waitAvg, ← ht.tsum_eq, ← ht.summable.tsum_sub (hq.summable b n),
    ← (hf.summable b n).tsum_sub (hg.summable b n)]
  refine ((hf.summable b n).sub (hg.summable b n)).tsum_le_tsum (fun w => ?_)
    (ht.summable.sub (hq.summable b n))
  simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left (h (n + w.val.valSum))
    (by positivity : 0 ≤ ((2 : ℝ) ^ w.val.valSum)⁻¹)

private theorem tail_bound (hq : ForecastTest Q) {e : ℕ → ℂ} (he : ∀ n, ‖e n‖ ≤ 1 - Q n)
    (x : ResidueGroup s) :
    ‖dft s x e‖ ≤ 1 - waitAvg s (Q) 0 := by
  have hb : Bounded e := fun n => (he n).trans (sub_le_self _ (hq n).1)
  have h₀ := geometric_total s
  have h₁ := hq.summable s 0
  have h₂ := hb.summable_norm s s x
  refine (norm_tsum_le_tsum_norm h₂).trans ?_
  rw [← h₀.tsum_eq, waitAvg, ← h₀.summable.tsum_sub h₁]
  refine h₂.tsum_le_tsum (fun w => ?_) (h₀.summable.sub h₁)
  rw [term, norm_mul, norm_mul, AddChar.norm_apply, mul_one, norm_inv, norm_pow, Complex.norm_ofNat]
  simpa only [Nat.zero_add, mul_sub, mul_one] using
    mul_le_mul_of_nonneg_left (he w.val.valSum) (by positivity : 0 ≤ ((2 : ℝ) ^ w.val.valSum)⁻¹)

private theorem breakdown (F : ℕ → ℝ) (hq : ForecastTest Q)
    {L U δ : ℝ} (hl : 0 ≤ L) (hu : U ≤ 1) (ho : L ≤ U) (hd : 0 < δ)
    (hc : U - L ≤ 2 * δ)
    (h : ∀ n, L - F n ≤ 1 - Q n ∧ F n - U ≤ 1 - Q n)
    (hx : IsUnit x) {B : ℝ} (hb : Bound s B) :
    ‖dft s x (fun n => (F n : ℂ))‖ ≤ ‖refLawDft s x‖ + δ * B + (1 - waitAvg s Q 0) := by
  let a := (L + U) / 2
  let V n := max L (min U (F n))
  let g : ℕ → ℂ := fun n => ↑((V n - a)/δ)
  let e : ℕ → ℂ := fun n => ↑(F n - V n)
  have hg : Bounded g := by
    intro n
    unfold g
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    have huv : V n ≤ U := max_le ho (min_le_left _ _)
    have hlv : L ≤ V n := le_max_left _ _
    rw [abs_le]
    unfold a
    constructor <;> linarith only [hc,huv,hlv]
  have he (n : ℕ) : ‖e n‖ ≤ 1 - Q n := by
    unfold e V
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hh := (hq n).2
    rcases le_total U (F n) with hu' | hu'
    · rw [min_eq_left hu',max_eq_right ho]
      constructor <;> linarith only [hh,(h n).2,hu']
    rw [min_eq_right hu']
    rcases le_total L (F n) with hl' | hl'
    · rw [max_eq_right hl']
      constructor <;> linarith only [hh]
    rw [max_eq_left hl']
    constructor <;> linarith only [hh,(h n).1,hl']
  have he' : Bounded e := fun n => (he n).trans (sub_le_self _ (hq n).1)
  have h1 : Bounded (fun _ => 1) := fun _ => by simp
  have eq : dft s x (fun n => (F n : ℂ)) =
      (a : ℂ) * refLawDft s x + (δ : ℂ) * dft s x g + dft s x e := by
    rw [← dft_one]
    unfold dft core
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((h1.summable_norm s s x).of_norm.mul_left (a : ℂ)).tsum_add
        ((hg.summable_norm s s x).of_norm.mul_left (δ : ℂ)),
      ← (((h1.summable_norm s s x).of_norm.mul_left (a : ℂ)).add
        ((hg.summable_norm s s x).of_norm.mul_left (δ : ℂ))).tsum_add
          (he'.summable_norm s s x).of_norm]
    refine tsum_congr fun w => ?_
    simp only [term,g,e]
    have hd' : (δ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp
    ring
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (tail_bound hq he _))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hd, abs_of_nonneg (show 0 ≤ a by unfold a; linarith only [hl,ho])]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (show a ≤ 1 by unfold a; linarith only [hu,ho]))
    (mul_le_mul_of_nonneg_left (hb x hx g hg) hd.le)

noncomputable def width (F : ℕ → ℝ) (u R S : ℕ) : ℝ :=
  F (S + (2*u+R)) - F (S + (2*u-R))

theorem transform (hp : ForecastPower.Primitive) (hs : 1158 ≤ s) (hu : u ≤ 500000)
    (hr : 0 < R) (hr' : R < 2*u) (hc : 40*(4*u+2*R) ≤ (R-1)^2)
    (hbu : s + b = u) (hf : ForecastTest F) (hm : Monotone F)
    (S : ℕ) (hx : IsUnit x) :
    ‖dft s x (fun n => (waitAvg b F (S+n) : ℂ))‖ ^ 2 ≤
      (4 + 26240 * width F u R S) / (s : ℝ) ^ 5 := by
  let L := F (S+(2*u-R))
  let U := F (S+(2*u+R))
  let Q := keptMark u R
  have hq : ForecastTest Q := kept_test u R
  have hl : 0 ≤ L := (hf _).1
  have hu' : U ≤ 1 := (hf _).2
  have ho : L ≤ U := hm (by omega : S+(2*u-R) ≤ S+(2*u+R))
  have hh (n : ℕ) : L - F (S+n) ≤ 1 - Q n ∧ F (S+n) - U ≤ 1 - Q n := by
    unfold Q keptMark
    split
    · rename_i h
      unfold inside at h
      have lo : L ≤ F (S+n) := hm (by omega : S+(2*u-R) ≤ S+n)
      have hi : F (S+n) ≤ U := hm (by omega : S+n ≤ S+(2*u+R))
      constructor <;> linarith only [lo,hi]
    constructor <;> linarith only [hl,ho,hu',(hf (S+n)).1,(hf (S+n)).2]
  have ha (n : ℕ) : L - waitAvg b F (S+n) ≤ 1 - waitAvg b Q n ∧
      waitAvg b F (S+n) - U ≤ 1 - waitAvg b Q n := by
    have hf' : ForecastTest (fun i => F (S+i)) := fun i => hf _
    have l := avg_sub (fun _ => ⟨hl,ho.trans hu'⟩ : ForecastTest (fun _ => L)) hf' hq
      (fun i => (hh i).1) b n
    have r := avg_sub hf' (fun _ => ⟨hl.trans ho,hu'⟩ : ForecastTest (fun _ => U)) hq
      (fun i => (hh i).2) b n
    have he : waitAvg b (fun i => F (S+i)) n = waitAvg b F (S+n) := by
      simp only [waitAvg, Nat.add_assoc]
    rw [avg_const,he] at l
    rw [avg_const,he] at r
    exact ⟨l,r⟩
  let d := √((s : ℝ)^5)
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hd : 0 < d := by unfold d; positivity
  have he : d ^ 2 = (s : ℝ)^5 := Real.sq_sqrt (by positivity)
  have hb : Bound s (317 / d) := by
    intro y hy f hf
    apply le_of_sq_le_sq _ (by positivity)
    refine (Marked.power_bound_sq hs hy hf).trans ?_
    rw [div_pow, div_pow, he, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have href : ‖refLawDft s x‖ ≤ 1.6 / d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, he]
    exact (hp s (by omega) x hx).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hcost : 1 / (10 : ℝ)^16 ≤ 0.03 / d := by
    have hd' : d ≤ 300000000000000 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [he]
      exact (pow_le_pow_left₀ hs'.le
        (by exact_mod_cast (show s ≤ 500000 by omega) : (s : ℝ) ≤ 500000) 5).trans (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) hd]
    linarith only [hd']
  let δ := (U-L)/2 + 0.001
  have hd' : 0 < δ := by unfold δ; linarith only [ho]
  have hv := breakdown (fun n => waitAvg b F (S+n)) (hq.avg b) hl hu' ho hd'
    (by unfold δ; linarith only) ha hx hb
  rw [← waitAvg_add hq, hbu] at hv
  have hbound := hv.trans (add_le_add
    (add_le_add href le_rfl) ((outside hr' hr hc).trans hcost))
  refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
  have hh' : 1.6 / d + δ * (317 / d) + 0.03 / d ≤ (2 + 160 * (U-L)) / d := by
    rw [← mul_div_assoc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by unfold δ; linarith only [ho]) hd.le
  refine (pow_le_pow_left₀ ((norm_nonneg _).trans hbound) hh' 2).trans ?_
  rw [div_pow,he]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  change (2 + 160 * (U-L)) ^ 2 ≤ 4 + 26240 * (U-L)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ho) (show 0 ≤ 1 - (U-L) by linarith only [hl,hu'])]

private theorem width_range (hf : ForecastTest F) (N k : ℕ) :
    ∑ i ∈ range N, (F (i+k) - F i) ≤ (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : ∑ i ∈ range N, (F (i+(k+1)) - F (i+k)) = F (N+k) - F k := by
      simpa only [Nat.zero_add,Nat.add_right_comm,Nat.add_assoc] using
        sum_range_sub (fun i => F (i+k)) N
    have ht : ∑ i ∈ range N, (F (i+(k+1)) - F i) =
        (∑ i ∈ range N, (F (i+(k+1)) - F (i+k))) + ∑ i ∈ range N, (F (i+k) - F i) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [ht,he,Nat.cast_succ]
    linarith only [ih,(hf (N+k)).2,(hf k).1]

theorem width_sum (hf : ForecastTest F) (hm : Monotone F) (W : Finset ℕ)
    (u R H : ℕ) (hr : R ≤ 2*u) :
    ∑ S ∈ W, width F u R (S+H) ≤ 2 * (R:ℝ) := by
  have hsub : W ⊆ range (W.sup id + 1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
    sub_nonneg.mpr (hm (by omega : i+H+(2*u-R) ≤ i+H+(2*u+R))))).trans ?_
  have h := width_range (fun i => hf _ : ForecastTest (fun i => F (i+H+(2*u-R))))
    (W.sup id + 1) (2*R)
  have he (i : ℕ) : i+2*R+H+(2*u-R) = i+H+(2*u+R) := by omega
  simpa only [width,he,Nat.cast_mul,Nat.cast_ofNat] using h

#print axioms transform
#print axioms width_sum

end CollatzLocal.Narrow.Fourth.JointClock.Near
end
