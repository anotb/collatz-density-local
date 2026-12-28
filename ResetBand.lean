module

public import ResetMark

/-!
# Energy of a conductor band with a smoothed terminal mark

Charge each head count at its own residual conductor and sum the inverse
fifth powers. A 44-bit barrier and a four-square-root count window
suffice for all the bands used at the reset.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Smooth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

variable {m n H W R h q : ℕ}

/-- The range [m+1,n] of conductors and the two cut radii. -/
structure Safe (m n H W R : ℕ) : Prop where
  step : m < n
  positive : 0 < H
  size : 317*n ≤ 200*H
  width : 16*H ≤ W^2
  starts : 1158 + winHi H W ≤ m
  stops : n - winLo H W ≤ 500000
  ordered : winLo H W ≤ winHi H W
  radius : 0 < R
  fits : R < 2*(m - winHi H W)
  tail : 40*(4*(n - winLo H W) + 2*R) ≤ (R-1)^2

noncomputable def energy (m H W R : ℕ) : ℝ := 30 * price R ^ 2 *
  (1 / ((m - winHi H W : ℕ) : ℝ) ^ 4 - 1 / ((m+1 - winLo H W : ℕ) : ℝ) ^ 4)

private theorem integral (hs : Safe m n H W R) :
    (∑ d ∈ Icc (winLo H W) (winHi H W),
      price R ^ 2 / ((m + 1 - d : ℕ) : ℝ)^5) * 120 ≤ energy m H W R := by
  have ht := hs.starts
  have he (d : ℕ) : price R ^ 2 / ((m + 1 - d : ℕ) : ℝ)^5 =
      price R ^ 2 / 1000 ^ 5 * (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5 := by
    rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (by norm_num)]
  simp only [he, ← mul_sum]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (head_integral_sum hs.ordered (by omega : winHi H W < m))
      (by positivity : 0 ≤ price R ^ 2 / 1000 ^ 5)) (by norm_num : (0 : ℝ) ≤ 120)).trans_eq
        (by unfold energy; ring)

private theorem residue_bound (hp : ForecastPower.Primitive) (hs : Safe m n H W R)
    (hn : n ≤ q) (hh : 234100000 ≤ h) (K S : ℕ)
    {a d : ℕ} (ha : m < a) (ht : a ≤ n) (hd : d ∈ Icc (winLo H W) (winHi H W))
    (x : ResidueGroup (q-d)) (hx : IsUnit x) :
    ‖lawFT (suffixLaw (q-d) S (waitAvg h (clockWindow K))) (3 ^ ((q-d)-(a-d)) * x)‖ ^ 2 ≤
      price R ^ 2 / ((m+1-d : ℕ) : ℝ)^5 := by
  have hk := Nat.sub_le_sub_right (ht.trans hn) d
  rw [lawFT_lift_any hk _ _ (suffixLaw_proj hk S ((clockWindow_test K).avg h)) x,
    suffixLaw_fourier _ (((clockWindow_test K).avg h).avg _), ← waitAvg_add (clockWindow_test K)]
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  have h₃ := hs.starts
  have h₄ := hs.stops
  have h₅ := hs.fits
  have hc := hs.tail
  refine (smooth_transform hp (by omega : 1158 ≤ a-d) (by omega) hs.radius
    (by omega) (by omega) (by omega) K _ (hx.map _)).trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (pow_pos (Nat.cast_pos.mpr (by omega)) _)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)

theorem band (hp : ForecastPower.Primitive) (hs : Safe m n H W R)
    (hn : n ≤ q) (hh : 234100000 ≤ h) (K S : ℕ) :
    BandBound m n (suffixLaw q S (waitAvg h (clockWindow K)))
      (energy m H W R) (2 * (2 / 2 ^ 44)) := by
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
  let T := fun d => suffixLaw (q-d) (S+H) (waitAvg h (clockWindow K))
  have hi (w : BWord) (hw : w ∈ V) : ones w ∈ I := mem_Icc.mpr (mem_goodHeads.mp hw).2.2
  have ht := hs.starts
  have hd (d : ℕ) (hi : d ∈ I) : d < m := by have := (mem_Icc.mp hi).2; omega
  have hcap : (∑ d ∈ I, residueAvg n (fun y => headDensity n H V d y ^ 2)) ≤ 120 :=
    (headEnergy_safe hsize (goodHeads_subset_safe _ _ _) I).trans (by norm_num)
  let C := ∑ d ∈ I, price R ^ 2 / ((m + 1 - d : ℕ) : ℝ)^5
  have hc : 0 ≤ C := sum_nonneg fun _ _ => by positivity
  refine BandBound.of_detail hmn.le _ (headLaw q V T) ?_ ?_
  · refine (head_sum_energy hmn.le hn (headLaw q V T) H V I hc ?_).trans
      ((mul_le_mul_of_nonneg_left hcap hc).trans (integral hs))
    intro a hma han ξ hξ
    have hq (d : ℕ) (hdi : d ∈ I) : d ≤ q := by have := hd d hdi; omega
    let x := 3 ^ (q-a) * (ξ.val : ResidueGroup q)
    refine ⟨afterHead q H T x, headLaw_group (goodHeads_subset _ _ _) hi hq T
      (han.trans hn) ξ, ?_⟩
    refine sum_le_sum fun d hdi => ?_
    have h' : ‖afterHead q H T x d‖ ≤ √(price R ^ 2 / ((m+1-d : ℕ) : ℝ)^5) :=
      afterHead_bound (by omega) (han.trans hn) (by have := hd d hdi; omega) hξ T fun y hy =>
        Real.le_sqrt_of_sq_le (residue_bound hp hs hn hh K (S+H) hma han hdi y hy)
    exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (Real.sq_sqrt (by positivity))
  · refine (markedLeaf_loss S ((clockWindow_test K).avg h) (goodHeads_subset _ _ _)
      (fun w hw => by have := hd _ (hi w hw); omega)).trans ?_
    exact goodHeads_omitted_dyadic_le hs.positive (by have := hs.width; omega)

#print axioms band

end CollatzLocal.Narrow.Fourth.Smooth
end
