module

public import NearVariation
public import ResetBand

/-!
# Conductor bands averaged over starting times

For each possible head count, use the upper end of the conductor
band to set the common waiting time. Varying the residual conductor
then changes only the split of this wait. Thus every bound for that
head count uses the same interval in the monotone test.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock.Near

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active Smooth
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {m n H W R q : ℕ} {F : ℕ → ℝ}

noncomputable def unitPrice (F : ℕ → ℝ) (u R S : ℕ) : ℝ :=
  4 + 26240 * width F u R S

theorem unitPrice_nonneg (hm : Monotone F) (u R S : ℕ) : 0 ≤ unitPrice F u R S := by
  have hh : 0 ≤ width F u R S := sub_nonneg.mpr (hm (by omega : S+(2*u-R) ≤ S+(2*u+R)))
  unfold unitPrice
  positivity

noncomputable def priceSum (c R : ℕ) : ℝ := 4 * c + 52480 * R

noncomputable def energy (m H W c R : ℕ) : ℝ := 30 * priceSum c R *
  (1 / ((m - winHi H W : ℕ) : ℝ) ^ 4 - 1 / ((m+1 - winLo H W : ℕ) : ℝ) ^ 4)

noncomputable def localCost (m n H W R S : ℕ) (F : ℕ → ℝ) : ℝ :=
  (∑ d ∈ Icc (winLo H W) (winHi H W),
      unitPrice F (n-d) R (S+H) / ((m + 1 - d : ℕ) : ℝ)^5) * 120

private theorem integral {c : ℕ} (hs : Safe m n H W R) :
    (∑ d ∈ Icc (winLo H W) (winHi H W),
      priceSum c R / ((m + 1 - d : ℕ) : ℝ)^5) * 120 ≤ energy m H W c R := by
  have ht := hs.starts
  have hh : 0 ≤ priceSum c R := by unfold priceSum; positivity
  have he (d : ℕ) : priceSum c R / ((m + 1 - d : ℕ) : ℝ)^5 =
      priceSum c R / 1000 ^ 5 * (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5 := by
    rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (by norm_num)]
  simp only [he, ← mul_sum]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (head_integral_sum hs.ordered (by omega : winHi H W < m))
      (by positivity : 0 ≤ priceSum c R / 1000 ^ 5)) (by norm_num : (0 : ℝ) ≤ 120)).trans_eq
        (by unfold energy; ring)

theorem integrated (hs : Safe m n H W R) (hf : ForecastTest F) (hm : Monotone F)
    (V : Finset ℕ) : ∑ S ∈ V, localCost m n H W R S F ≤ energy m H W V.card R := by
  unfold localCost
  rw [← sum_mul,sum_comm]
  refine le_trans ?_ (integral hs)
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun d hd => ?_) (by norm_num)
  have hd' := (mem_Icc.mp hd).2
  have he := hs.fits
  have hl := hs.step
  have hw := width_sum hf hm V (n-d) R H (by omega)
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [unitPrice,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,priceSum]
  linarith only [hw]

private theorem residue_bound (hp : ForecastPower.Primitive) (hs : Safe m n H W R)
    (hn : n ≤ q) (hf : ForecastTest F) (hm : Monotone F) (S : ℕ)
    {a d : ℕ} (ha : m < a) (ht : a ≤ n) (hd : d ∈ Icc (winLo H W) (winHi H W))
    (x : ResidueGroup (q-d)) (hx : IsUnit x) :
    ‖lawFT (suffixLaw (q-d) S F) (3 ^ ((q-d)-(a-d)) * x)‖ ^ 2 ≤
      unitPrice (waitAvg (q-n) F) (n-d) R S / ((m+1-d : ℕ) : ℝ)^5 := by
  have hk := Nat.sub_le_sub_right (ht.trans hn) d
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  have h₃ := hs.starts
  have h₄ := hs.stops
  have h₅ := hs.fits
  have hc := hs.tail
  have he : (q-d) - (a-d) = (n-a)+(q-n) := by omega
  rw [lawFT_lift_any hk _ _ (suffixLaw_proj hk S hf) x, suffixLaw_fourier _ (hf.avg _)]
  rw [he, waitAvg_add hf]
  have hmon := avg_mono hf hm (q-n)
  refine (transform hp (by omega : 1158 ≤ a-d) (by omega : n-d ≤ 500000) hs.radius
    (by omega) (by omega) (by omega : a-d+(n-a) = n-d) (hf.avg _) hmon S (hx.map _)).trans ?_
  exact div_le_div_of_nonneg_left (unitPrice_nonneg hmon _ _ _)
    (pow_pos (Nat.cast_pos.mpr (by omega)) _)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)

theorem band (hp : ForecastPower.Primitive) (hs : Safe m n H W R)
    (hn : n ≤ q) (hf : ForecastTest F) (hm : Monotone F) (S : ℕ) :
    BandBound m n (suffixLaw q S F)
      (localCost m n H W R S (waitAvg (q-n) F)) (2 * (2 / 2 ^ 44)) := by
  have hmn := hs.step
  have hsize : 3 ^ n ≤ 2 ^ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 200, pow_mul]
    calc
      (3 ^ 200) ^ n ≤ (2 ^ 317) ^ n := Nat.pow_le_pow_left (by decide +kernel) _
      _ ≤ 2 ^ (H * 200) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by have := hs.size; omega)
  let V := goodHeads (2 ^ 44) H W
  let I := Icc (winLo H W) (winHi H W)
  let T := fun d => suffixLaw (q-d) (S+H) F
  have hi (w : BWord) (hw : w ∈ V) : ones w ∈ I := mem_Icc.mpr (mem_goodHeads.mp hw).2.2
  have ht := hs.starts
  have hd (d : ℕ) (hi : d ∈ I) : d < m := by have := (mem_Icc.mp hi).2; omega
  have hcap : (∑ d ∈ I, residueAvg n (fun y => headDensity n H V d y ^ 2)) ≤ 120 :=
    (headEnergy_safe hsize (goodHeads_subset_safe _ _ _) I).trans (by norm_num)
  let C := ∑ d ∈ I, unitPrice (waitAvg (q-n) F) (n-d) R (S+H) / ((m + 1 - d : ℕ) : ℝ)^5
  have hn0 (d : ℕ) := unitPrice_nonneg (avg_mono hf hm (q-n)) (n-d) R (S+H)
  have hc : 0 ≤ C := sum_nonneg fun d _ => div_nonneg (hn0 d) (by positivity)
  refine BandBound.of_detail hmn.le _ (headLaw q V T) ?_ ?_
  · refine (head_sum_energy hmn.le hn (headLaw q V T) H V I hc ?_).trans
      (mul_le_mul_of_nonneg_left hcap hc)
    intro a hma han ξ hξ
    have hq (d : ℕ) (hdi : d ∈ I) : d ≤ q := by have := hd d hdi; omega
    let x := 3 ^ (q-a) * (ξ.val : ResidueGroup q)
    refine ⟨afterHead q H T x, headLaw_group (goodHeads_subset _ _ _) hi hq T
      (han.trans hn) ξ, ?_⟩
    refine sum_le_sum fun d hdi => ?_
    have h' : ‖afterHead q H T x d‖ ≤ √(unitPrice (waitAvg (q-n) F) (n-d) R (S+H) / ((m+1-d : ℕ) : ℝ)^5) :=
      afterHead_bound (by omega) (han.trans hn) (by have := hd d hdi; omega) hξ T fun y hy =>
        Real.le_sqrt_of_sq_le (residue_bound hp hs hn hf hm (S+H) hma han hdi y hy)
    exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (Real.sq_sqrt (div_nonneg (hn0 d) (by positivity)))
  · refine (markedLeaf_loss S hf (goodHeads_subset _ _ _)
      (fun w hw => by have := hd _ (hi w hw); omega)).trans ?_
    exact goodHeads_omitted_dyadic_le hs.positive (by have := hs.width; omega)

#print axioms integrated
#print axioms band

end CollatzLocal.Narrow.Fourth.JointClock.Near
end
