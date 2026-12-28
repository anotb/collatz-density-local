module

public import BookingTerminal

/-!
# A centered time mark at each remaining conductor

The mark lies in [0,1]. Splitting it into a constant and a bounded
signed part gives the half-sum of the unmarked and marked Fourier
bounds. The resulting square costs at most 160² divided by s⁵.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Half

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked Active

variable {s m n H W q : ℕ} {F : ℕ → ℝ}

theorem centered (hp : ForecastPower.Primitive) (hs : 1158 ≤ s) (hF : ForecastTest F)
    (S : ℕ) (x : ResidueGroup s) (hx : IsUnit x) :
    ‖dft s x (fun n => (F (S+n) : ℂ))‖ ^ 2 ≤ 160^2 / (s : ℝ)^5 := by
  let g (n : ℕ) : ℂ := ((2*F (S+n)-1 : ℝ) : ℂ)
  have hg : Bounded g := by
    intro n
    rw [show g n = ((2*F (S+n)-1 : ℝ) : ℂ) by rfl,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [(hF (S+n)).1,(hF (S+n)).2]
  have ho : Bounded (fun _ => 1) := fun _ => by simp
  have he : 2 * dft s x (fun n => (F (S+n) : ℂ)) = refLawDft s x + dft s x g := by
    rw [← dft_one]
    unfold dft core
    rw [← tsum_mul_left, ← (ho.summable_norm s s x).of_norm.tsum_add
      (hg.summable_norm s s x).of_norm]
    refine tsum_congr fun w => ?_
    unfold term g
    push_cast
    ring
  let a := √((s : ℝ)^5)
  have ha : a^2 = (s : ℝ)^5 := Real.sq_sqrt (by positivity)
  have hx' : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have ha' : 0 < a := by unfold a; positivity
  have h₁ : ‖refLawDft s x‖ ≤ 2 / a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,ha]
    exact (hp s (by omega) x hx).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have h₂ : ‖dft s x g‖ ≤ 317 / a := by
    apply le_of_sq_le_sq _ (by positivity)
    have hb := power_bound_sq hs hx hg
    rw [div_pow, ← mul_div_assoc] at hb
    rw [div_pow,ha]
    exact hb.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have h₃ := (norm_add_le (refLawDft s x) (dft s x g)).trans (add_le_add h₁ h₂)
  rw [← he,norm_mul,Complex.norm_ofNat] at h₃
  rw [← ha,← div_pow]
  rw [← add_div, le_div_iff₀ ha'] at h₃
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [le_div_iff₀ ha']
  linarith only [h₃]

noncomputable def energy (m H W : ℕ) : ℝ := 30 * 160^2 *
  (1 / ((m - winHi H W : ℕ) : ℝ)^4 - 1 / ((m+1 - winLo H W : ℕ) : ℝ)^4)

private theorem integral (hlo : winLo H W ≤ winHi H W) (hc : 1158 + winHi H W ≤ m) :
    (∑ d ∈ Icc (winLo H W) (winHi H W),
      160 ^ 2 / ((m + 1 - d : ℕ) : ℝ)^5) * 120 ≤ energy m H W := by
  have he (d : ℕ) : (160 : ℝ)^2 / ((m + 1 - d : ℕ) : ℝ)^5 =
      160^2 / 1000 ^ 5 * (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5 := by
    rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (by norm_num)]
  simp only [he, ← mul_sum]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (head_integral_sum hlo (by omega : winHi H W < m))
      (by positivity : (0 : ℝ) ≤ 160^2 / 1000 ^ 5)) (by norm_num : (0 : ℝ) ≤ 120)).trans_eq
        (by unfold energy; ring)

private theorem residue_bound (hp : ForecastPower.Primitive) (hc : 1158 + winHi H W ≤ m)
    (S : ℕ) (hF : ForecastTest F)
    {a d : ℕ} (ha : m < a) (ht : a ≤ q) (hd : d ∈ Icc (winLo H W) (winHi H W))
    (x : ResidueGroup (q-d)) (hx : IsUnit x) :
    ‖lawFT (suffixLaw (q-d) S F) (3 ^ ((q-d)-(a-d)) * x)‖ ^ 2 ≤
      160^2 / ((m+1-d : ℕ) : ℝ)^5 := by
  have hk := Nat.sub_le_sub_right ht d
  rw [lawFT_lift_any hk _ _ (suffixLaw_proj hk S hF) x, suffixLaw_fourier _ (hF.avg _)]
  have := (mem_Icc.mp hd).2
  refine (centered hp (by omega : 1158 ≤ a-d) (hF.avg _) S _ (hx.map _)).trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (pow_pos (Nat.cast_pos.mpr (by omega)) _)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)

theorem band (hp : ForecastPower.Primitive) (hmn : m ≤ n) (hn : n ≤ q)
    (hc : 1158 + winHi H W ≤ m) (hlo : winLo H W ≤ winHi H W)
    (hs : 317*n ≤ 200*H) (hH : 0 < H) (hw : 16*H ≤ W^2)
    (S : ℕ) (hF : ForecastTest F) :
    BandBound m n (suffixLaw q S F) (energy m H W) (2 * (2 / 2 ^ 44)) := by
  have hsize : 3 ^ n ≤ 2 ^ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 200, pow_mul]
    calc
      (3 ^ 200) ^ n ≤ (2 ^ 317) ^ n := Nat.pow_le_pow_left (by decide +kernel) _
      _ ≤ 2 ^ (H * 200) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  let V := goodHeads (2 ^ 44) H W
  let I := Icc (winLo H W) (winHi H W)
  let T := fun d => suffixLaw (q-d) (S+H) F
  have hi (w : BWord) (hw : w ∈ V) : ones w ∈ I := mem_Icc.mpr (mem_goodHeads.mp hw).2.2
  have hd (d : ℕ) (hi : d ∈ I) : d < m := by have := (mem_Icc.mp hi).2; omega
  have hcap : (∑ d ∈ I, residueAvg n (fun y => headDensity n H V d y ^ 2)) ≤ 120 :=
    (headEnergy_safe hsize (goodHeads_subset_safe _ _ _) I).trans (by norm_num)
  let C := ∑ d ∈ I, 160^2 / ((m + 1 - d : ℕ) : ℝ)^5
  have hc' : 0 ≤ C := sum_nonneg fun _ _ => by positivity
  refine BandBound.of_detail hmn _ (headLaw q V T) ?_ ?_
  · refine (head_sum_energy hmn hn (headLaw q V T) H V I hc' ?_).trans
      ((mul_le_mul_of_nonneg_left hcap hc').trans (integral hlo hc))
    intro a hma han ξ hξ
    have hq (d : ℕ) (hdi : d ∈ I) : d ≤ q := by have := hd d hdi; omega
    let x := 3 ^ (q-a) * (ξ.val : ResidueGroup q)
    refine ⟨afterHead q H T x, headLaw_group (goodHeads_subset _ _ _) hi hq T
      (han.trans hn) ξ, ?_⟩
    refine sum_le_sum fun d hdi => ?_
    have h' : ‖afterHead q H T x d‖ ≤ √(160 ^ 2 / ((m+1-d : ℕ) : ℝ)^5) :=
      afterHead_bound (by omega) (han.trans hn) (by have := hd d hdi; omega) hξ T fun y hy =>
        Real.le_sqrt_of_sq_le (residue_bound hp hc (S+H) hF hma (han.trans hn) hdi y hy)
    exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (Real.sq_sqrt (by positivity))
  · refine (markedLeaf_loss S hF (goodHeads_subset _ _ _)
      (fun w hw => by have := hd _ (hi w hw); omega)).trans ?_
    exact goodHeads_omitted_dyadic_le hH (by omega)

#print axioms centered
#print axioms band

end CollatzLocal.Narrow.Fourth.Half
end

