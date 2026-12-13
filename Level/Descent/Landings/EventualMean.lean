module

public import Level.Descent.Landings.EventualNet
import all Level.Descent.Density.Near
import all Level.Descent.Density.Uniform

/-!
# Identification of the limiting proportion

At any fixed depth the parity slices are fixed periodic weights. Their
limits identify the signed flux. Trimming the increasing depth then
gives the ordinary mean along powers, and nearby dilations fill the gaps.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TailDensity

open Finset Filter Topology Descent

variable {F P : ℕ → Prop} {M k : ℕ}

/-- Multiplicatively independent dilations give a fine geometric mesh. -/
private theorem mesh (hf : After M F) {δ : ℝ} (hd : 0 < δ) :
    ∃ a b : ℕ, Dilation F a ∧ Dilation F b ∧ 1 < (a:ℝ) / b ∧ (a:ℝ) / b ≤ 1 + δ := by
  obtain ⟨h₂,h₃⟩ := dilations hf
  obtain ⟨i,j,hl,hu⟩ := Descent.near_phase hd
  have ht (n : ℕ) : Dilation F (Descent.levelTwo n) := h₂.pow _
  have hi : (0:ℝ) < Descent.levelTwo i := by exact_mod_cast Descent.phase_pos i
  have hj : (0:ℝ) < Descent.levelTwo j := by exact_mod_cast Descent.phase_pos j
  have hp : 0 < Descent.phaseThree j := zero_lt_one.trans_le (Descent.phase_interval j).1
  refine ⟨_,_,(h₃.pow i).mul (ht j), (h₃.pow j).mul (ht i), ?_⟩
  have he : (↑(3^i * Descent.levelTwo j : ℕ) : ℝ) / ↑(3^j * Descent.levelTwo i : ℕ) =
      Descent.phaseThree i / Descent.phaseThree j := by
    unfold Descent.phaseThree
    push_cast
    field_simp
  rw [he, one_lt_div hp, div_le_iff₀ hp]
  exact ⟨hl,hu⟩

theorem slow (hf : After M F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, n ≤ x → x ≤ 6 * n → |average F x - average F n| ≤ ε := by
  let δ := ε / 3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,b,ha,hb,hr,hu⟩ := mesh hf hd
  let R := (a:ℝ) / b
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt 6 hr
  obtain ⟨j,hj⟩ := eventually_atTop.mp
    ((Descent.powers_approx ha hd K).and (Descent.powers_approx hb hd K))
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_ge_atTop j] with n hn h x hx h6
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ x/n := (one_le_div hn').mpr (by exact_mod_cast hx)
  have h2 : (x:ℝ)/n ≤ 6 := (div_le_iff₀ hn').mpr (by exact_mod_cast h6)
  obtain ⟨i,hlo,hhi⟩ := exists_nat_pow_near h1 hr
  have hi : i < K := lt_of_not_ge fun hle =>
    hK.not_ge ((pow_le_pow_right₀ hr.le hle).trans (hlo.trans h2))
  have eq (q : ℕ) : (a:ℝ)^q / (b:ℝ)^q = R^q := (div_pow ..).symm
  have lo : (x:ℝ) / n ≤ (1 + δ) * R^i := by
    rw [pow_succ'] at hhi
    exact hhi.le.trans (mul_le_mul_of_nonneg_right hu (pow_nonneg (zero_le_one.trans hr.le) i))
  have up : R^(i+1) ≤ (1 + δ) * ((x:ℝ) / n) := by
    rw [pow_succ']
    exact mul_le_mul hu hlo (pow_nonneg (zero_le_one.trans hr.le) _) (by positivity)
  have hL := Descent.compare_pair (a := a^i) (b := b^i) (x := x) F (pow_pos hb.1 _) hn hd
    (by rw [Nat.cast_pow, Nat.cast_pow, eq]; exact hlo)
    (by rw [Nat.cast_pow, Nat.cast_pow, eq]; exact lo)
  have hU := Descent.compare_reverse (a := a^(i+1)) (b := b^(i+1)) F (pow_pos hb.1 _) hn
    (hn.trans_le hx) hd (by rw [Nat.cast_pow, Nat.cast_pow, eq]; exact hhi.le)
    (by rw [Nat.cast_pow, Nat.cast_pow, eq]; exact up)
  have p := (hj n h).1
  have q := (hj x (h.trans hx)).2
  have H : ε = 3 * δ := by unfold δ; ring
  rw [abs_sub_le_iff]
  constructor
  · linarith only [H, hU, abs_lt.mp (p _ hi), abs_lt.mp (q _ hi)]
  · linarith only [H, hL, abs_lt.mp (p i hi.le), abs_lt.mp (q i hi.le)]

private theorem slice [DecidablePred P] (hf : After M F)
    (hh : ∀ x, P (3 ^ k + x) ↔ ¬ P x) {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 6) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ (Ico (u*n) (v*n)).filter P, ticket F k i) -
      average F n / 2 * (Real.log v - Real.log u)) atTop (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε / 20
  have hd : 0 < δ := by unfold δ; positivity
  have hz : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (periodic hf (slice_period hh)).ratio δ hd)
  filter_upwards [slow hf hd, eventually_ge_atTop N, hz.eventually (gt_mem_nhds hd),
    eventually_gt_atTop (0:ℕ)] with n hs hn hz' hp
  let f := fun i => lamp F i * sliceWeight P k i
  have hb (x : ℕ) (hx : n ≤ x) (hx' : x ≤ 6*n) :
      |ratioSum f x - average F n / 2| ≤ 2 * δ := by
    have h := hN x (hn.trans hx)
    rw [Real.dist_eq, sub_zero, sub_div, mul_div_assoc] at h
    change |ratioSum f x - 1/2 * average F x| < δ at h
    rw [abs_le]
    constructor <;> linarith only [hd, abs_lt.mp h, abs_le.mp (hs x hx hx')]
  have ha := Nat.le_mul_of_pos_left n hu
  have hab := Nat.mul_le_mul_right n huv
  have h₁ := abel_error f hp ha hab (Nat.mul_le_mul_right n hv) (by positivity) hb
  have h₂ := harmonic_error (hp.trans_le ha) hab
  have hv' := hu.trans huv
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), add_sub_add_right_eq_sub] at h₂
  have h₃ := h₂.trans ((one_div_le_one_div_of_le (by positivity : (0:ℝ) < n)
    (by exact_mod_cast ha : (n:ℝ) ≤ (u:ℝ)*n)).trans (le_of_lt hz'))
  have h₄ : |average F n / 2 * (octaveMass (u*n) (v*n) - (Real.log v - Real.log u))| ≤ δ := by
    rw [abs_mul, abs_of_nonneg (by linarith [(average_mem F n).1] : (0:ℝ) ≤ average F n / 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(average_mem F n).2])).trans h₃
  have hsum : (∑ i ∈ (Ico (u*n) (v*n)).filter P, ticket F k i) =
      ∑ i ∈ Ico (u*n) (v*n), f i / i := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h₁ : P i <;> by_cases h₂ : F i <;> simp [f, lamp, sliceWeight, ticket, h₁, h₂]
  rw [Real.dist_eq, sub_zero, hsum]
  rw [mul_sub] at h₄
  refine lt_of_le_of_lt (abs_sub_le _ (average F n / 2 * octaveMass (u*n) (v*n)) _) ?_
  linarith only [h₁,h₄,show ε = 20 * δ by unfold δ; ring,hd]

private theorem fixed (hf : After M F) (k : ℕ) :
    Tendsto (fun n => net F n k - kappa * average F n) atTop (𝓝 0) := by
  have hodd : (3:ℕ)^k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have he := slice (P := fun x => ¬Odd x) (k := k) hf
    (by intro x; simp only [Nat.odd_iff]; omega) (by decide : 1 ≤ (3:ℕ))
    (by decide : 3 ≤ (6:ℕ)) le_rfl
  have ho := slice (P := Odd) (k := k) hf
    (by intro x; simp only [Nat.odd_iff]; omega) (by decide : 1 ≤ (2:ℕ))
    (by decide : 2 ≤ (3:ℕ)) (by decide)
  have h := he.sub ho
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold net partE partO kappa
  push_cast
  rw [show (6:ℝ) = 3*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

theorem identify (hf : After M F) :
    Tendsto (fun t => current F t - kappa * average F (stretch t)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h₀ : Tendsto (fun q : ℕ => 376000 / (q:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨q,hq,hε⟩ := ((eventually_ge_atTop 92000).and
    (h₀.eventually (gt_mem_nhds (half_pos he)))).exists
  have ht := (fixed hf q).comp stretch_top
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (by positivity), eventually_ge_atTop q]
    with t hh hq'
  have h := trim_net F (stretch_pos t) hq (by omega : q ≤ 4999 + t)
    (stretch_dvd (by decide : 4999 ≤ 116999) t)
  simp only [current, Real.dist_eq, sub_zero, Function.comp_apply] at hh ⊢
  refine lt_of_le_of_lt (abs_sub_le _ (net F (stretch t) q) _) ?_
  change 376000 / (q:ℝ) < ε/2 at hε
  linarith only [hh, h, hε]

theorem mean (hf : After M F) : ∃ p : ℝ, Tendsto (average F) atTop (𝓝 p) := by
  obtain ⟨L, hL⟩ := current_limit hf
  have hκ : 0 < kappa := lt_trans (by norm_num) kappa_lower
  have hp : Tendsto (fun t => average F (stretch t)) atTop (𝓝 (L / kappa)) := by
    have h := (hL.sub (identify hf)).div_const kappa
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp only [sub_sub_cancel]
    field_simp
  refine ⟨L / kappa, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨j, hj⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hp _ (half_pos he)).and
      (stretch_top.eventually (slow hf (half_pos he))))
  filter_upwards [eventually_ge_atTop (stretch j)] with n hn
  obtain ⟨t,ht,hl,hu⟩ := cover_scale hn
  obtain ⟨h₁,h₂⟩ := hj t ht
  rw [Real.dist_eq] at h₁ ⊢
  refine lt_of_le_of_lt (abs_sub_le _ (average F (stretch t)) _) ?_
  linarith only [h₁, h₂ n hl (by omega)]

end CollatzLocal.Narrow.TailDensity
end
