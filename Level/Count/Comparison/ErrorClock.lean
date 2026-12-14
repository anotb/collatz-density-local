module

public import Level.Count.Comparison.ErrorMark
public import Level.Count.Forecast.ForecastProj
public import Level.Count.Comparison.ErrorBase
public import Level.Five.HeadClip
public import Level.Five.HeadCollision
public import Level.Five.PrefixCrestFinal

/-!
# A later band with a bounded mark on the total time

Use the common lower limit on the residual conductor for all retained
counts and square the marked power bound before summation. Only one
binary cut is made for this band.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

variable {l u q r W H : ℕ} {F : ℕ → ℝ}

private theorem clock_tail_sq {a d : ℕ}
    (hr : 1158 ≤ r) (hd : r ≤ a-d) (ha : a ≤ q)
    (S : ℕ) (hF : ForecastTest F)
    (x : ResidueGroup (q-d)) (hx : IsUnit x) :
    ‖lawFT (suffixLaw (q-d) S F) (3 ^ ((q-d)-(a-d)) * x)‖ ^ 2 ≤
      (10 : ℝ) ^ 5 / (r : ℝ) ^ 5 := by
  have hk := Nat.sub_le_sub_right ha d
  rw [lawFT_lift_any hk _ _ (suffixLaw_proj hk S hF) x,
    suffixLaw_fourier _ (hF.avg _)]
  have hpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (Marked.power_bound_sq (hr.trans hd) (hx.map _)
    (timeMark_bounded _ (hF.avg _))).trans ?_
  rw [div_pow, ← mul_div_assoc, show (0.00001 : ℝ) ^ 2 * 1000 ^ 5 = 10 ^ 5 by norm_num]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hpos.le (Nat.cast_le.mpr hd) _)

theorem clock_head_energy (hl : l ≤ u) (hu : u ≤ q) (hr : 1158 ≤ r)
    (hs : 3 ^ u ≤ 2 ^ H) (hd : r + H / 2 + W ≤ l + 1)
    (S : ℕ) (hF : ForecastTest F) :
    residueAvg q (fun x => detail l u
      (headLaw q (goodHeads (2 ^ 48) H W) (fun d => suffixLaw (q-d) (S+H) F)) x ^ 2) ≤
      134 * 10 ^ 5 * (2 * (W : ℝ) + 1) / (r : ℝ) ^ 5 := by
  let V := goodHeads (2 ^ 48) H W
  let I := Icc (winLo H W) (winHi H W)
  let T := fun d => suffixLaw (q-d) (S+H) F
  have hi (w : BWord) (hw : w ∈ V) : ones w ∈ I := mem_Icc.mpr (mem_goodHeads.mp hw).2.2
  have hupp (d : ℕ) (hi : d ∈ I) : d ≤ H / 2 + W := by
    have h := (mem_Icc.mp hi).2
    unfold winHi at h
    omega
  have hcard : I.card ≤ 2*W + 1 := by
    unfold I winLo winHi
    rw [Nat.card_Icc]
    omega
  have hc : (I.card : ℝ) ≤ 2 * W + 1 := by exact_mod_cast hcard
  have hcap : (∑ d ∈ I, residueAvg u (fun y => headDensity u H V d y ^ 2)) ≤ 134 :=
    (head_collision_dyadic hs (goodHeads_subset_safe _ _ _) I).trans (by norm_num)
  let K := (2 * (W : ℝ) + 1) * ((10 : ℝ) ^ 5 / (r : ℝ) ^ 5)
  have hk : 0 ≤ K := by unfold K; positivity
  refine (head_sum_energy hl hu (headLaw q V T) H V I hk ?_).trans ?_
  · intro a hla hau ξ hξ
    let x := 3 ^ (q-a) * (ξ.val : ResidueGroup q)
    have hq (d : ℕ) (hdi : d ∈ I) : d ≤ q := by have := hupp d hdi; omega
    refine ⟨afterHead q H T x, headLaw_group (goodHeads_subset _ _ _) hi hq T (hau.trans hu) ξ, ?_⟩
    calc
      _ ≤ ∑ _d ∈ I, (10 : ℝ) ^ 5 / (r : ℝ) ^ 5 := by
        refine sum_le_sum fun d hdi => ?_
        have h := hupp d hdi
        have h' : ‖afterHead q H T x d‖ ≤ √((10 : ℝ) ^ 5 / (r : ℝ) ^ 5) :=
          afterHead_bound (by omega) (hau.trans hu) (by omega) hξ T fun y hy =>
            Real.le_sqrt_of_sq_le (clock_tail_sq (d := d) hr (by omega) (hau.trans hu)
              (S+H) hF y hy)
        exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (Real.sq_sqrt (by positivity))
      _ ≤ K := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
  · exact (mul_le_mul_of_nonneg_left hcap hk).trans_eq (by unfold K; ring)

/-- The budget has room for twice the discarded-head estimate. -/
theorem error_clock (hl : l ≤ u) (hu : u ≤ q) (hr : 1158 ≤ r)
    (hw : 18 * ((317*u+199)/200) ≤ W ^ 2) (hp : 0 < (317*u+199)/200)
    (hd : r + ((317*u+199)/200)/2 + W ≤ l+1) (S : ℕ) (hF : ForecastTest F) :
    BandBound l u (suffixLaw q S F)
      (134 * 10 ^ 5 * (2 * (W : ℝ) + 1) / (r : ℝ) ^ 5) (2 * (4 * (1 / 2 ^ 48))) := by
  let H := (317*u+199)/200
  have hs : 3 ^ u ≤ 2 ^ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm u 200, pow_mul]
    calc
      (3 ^ 200) ^ u ≤ (2 ^ 317) ^ u := Nat.pow_le_pow_left (by decide +kernel) _
      _ ≤ 2 ^ (H * 200) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by unfold H; omega)
  have hc (w : BWord) (hw : w ∈ goodHeads (2 ^ 48) H W) : ones w < q := by
    have h := (mem_goodHeads.mp hw).2.2.2
    unfold winHi H at h
    omega
  refine BandBound.of_detail hl _ _ (clock_head_energy hl hu hr hs hd S hF) ?_
  refine (markedLeaf_loss S hF (goodHeads_subset _ _ _) hc).trans ?_
  exact (goodHeads_omitted_dyadic_le (c := 48) (w := W) hp (by omega)).trans (by norm_num)

end CollatzLocal.Narrow
end
