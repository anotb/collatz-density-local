module
public import D37DeltaOctScale
public import D37DeltaOctSix
public import D37DeltaOctCompare
public import D37DeltaOctMove

/-! From the three-bit comparison to a radius for every useful width. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
open Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

theorem cmp60 : Compare 0.60 := compare variance60

theorem early {m k : ℕ} (hm : m ≤ 56) (hk : k ≤ 10) {g : ℝ} (hg : (m:ℝ)+20 ≤ g) :
    Radius m k (score k * Real.sqrt (4/g)) := by
  have hp := Sharp.pos m
  have hp' : 0 < g := lt_of_lt_of_le (by positivity) hg
  refine thin ?_ (Sharp.radius m k)
  have hu := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (score_nonneg k) (crit hk) 2) hp.le
  have hv := mul_le_mul_of_nonneg_right ((small_den hm).trans hg) (sq_nonneg (k:ℝ))
  apply (sq_le_sq₀ (mul_nonneg (score_nonneg _) (by positivity))
    (mul_nonneg (by positivity) (Sharp.apos m).le)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,Sharp.square]
  field_simp
  linarith only [hu,hv]

theorem low {m k : ℕ} (hm : 54 ≤ m) (ht : m ≤ 960) (hk : k ≤ 2) :
    Radius m k (score k * gear m) := by
  have hp := Sharp.pos m
  have hp' := scale_pos hm
  have hu : Sharp.den m ≤ scale m := by linarith only [base_den ht,scale_floor hm]
  have he : score k = (k:ℝ) := by simp [score,Nat.sub_eq_zero_of_le hk]
  rw [he]
  refine thin ?_ (Sharp.radius m k)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left (by norm_num) hp hu

theorem radius {m k : ℕ} (hm : 54 ≤ m) (ht : m ≤ 960) (hk : k ≤ 10) :
    Radius m k (score k * gear m) := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases h : m ≤ 56
    · exact early h hk (scale_floor hm)
    by_cases h' : k ≤ 2
    · exact low hm ht h'
    obtain ⟨n,rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
    have hn : 54 ≤ n := by omega
    have gp := gear_pos hn
    obtain ⟨ha,hb⟩ := guard hn hk
    have he : score k * gear (n+3) =
        gear (n+3) / gear n * (score k * gear n) := by field_simp
    rw [he]
    refine lift cmp60 (by omega) (mul_pos rate_pos gp) ha
      (mul_nonneg (score_nonneg k) gp.le) hb (div_pos (gear_pos hm) gp) (step hn) ?_
    intro j hj
    refine thin ?_ (ih n (by omega) (k:=k-j) hn (by omega) (by omega))
    linarith only [mul_le_mul_of_nonneg_right (price_move (show j ≤ k by omega)) gp.le]

theorem bound {m k c : ℕ} (ht : m ≤ 960) (hk : k ≤ 10)
    (hc : (500*c)^2*(m+29) ≤ (1024*(500*k+59*(k-2)))^2) :
    Radius m k ((c:ℝ)/512) := by
  have ha : ((500:ℝ)*c)^2*(m+29) ≤
      (1024*(500*(k:ℝ)+59*((k-2:ℕ):ℝ)))^2 := by exact_mod_cast hc
  have hh : (c:ℝ)^2*(m+29) ≤ (1024*score k)^2 := by unfold score; linarith only [ha]
  have root {g : ℝ} (hg : 0 < g) (hb : g ≤ m+29) :
      (c:ℝ)/512 ≤ score k * Real.sqrt (4/g) := by
    have h' := (mul_le_mul_of_nonneg_left hb (sq_nonneg (c:ℝ))).trans hh
    apply (sq_le_sq₀ (by positivity) (mul_nonneg (score_nonneg k) (by positivity))).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [h']
  rcases le_or_gt 54 m with h|h
  · exact thin (root (scale_pos h) (scale_bound ht)) (radius h ht hk)
  exact thin (root (g:=(m:ℝ)+20) (by positivity) (by linarith)) (early (by omega) hk le_rfl)

#print axioms cmp60
#print axioms radius
#print axioms bound
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
