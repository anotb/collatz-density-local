module

public import Level.Descent.Landings.EventualBias
import all Level.Descent.Density.Flux
import all Level.Descent.Density.Climb
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Convergence of a single signed flux

The estimate for two nearby trit depths applies to consecutive depths.
Consequently a single flux, with its depth incremented whenever the
observation scale triples, has summable differences on the tail.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TailDensity

open Finset Filter Topology CollatzPosDens.Level.FixedTime Descent

variable {F : ℕ → Prop} {M a k : ℕ}

/-- The two pullback formulas need only one label equality each.
Use them for the constant predicate at that point. -/
private theorem pull (hf : After M F) (ha : M ≤ a) (hb : 2 ^ 640 ≤ a) (k : ℕ) :
    full F (k + 1) (3 * a) (9 * a) =
      partE F (k + 1) (6 * a) (18 * a) + partO F k (2 * a) (6 * a) - defect F k a := by
  classical
  have localLabel (x : ℕ) : Stable (fun _ => F x) := fun _ _ => Iff.rfl
  have hy : ∀ y, Odd y → (3 * a ≤ tmap y ∧ tmap y < 9 * a ↔ 2 * a ≤ y ∧ y < 6 * a) := by
    intro y h
    have := (step_back h).2.2
    omega
  have hu := step_interval k _ _ _ _ (fun y => if F y then 1 / (y : ℝ) else 0) hy
  rw [show 2 * (3 * a) = 6 * a by omega, show 2 * (9 * a) = 18 * a by omega] at hu
  refine Eq.trans (sum_congr rfl fun y _ => ?_) (hu.trans ?_)
  · unfold ticket
    split <;> ring
  rw [partE, partO, defect, add_sub_assoc, ← sum_sub_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro y h
    have lo := (mem_Ico.mp (mem_filter.mp h).1).1
    simpa only [ticket, hf y (by omega)] using
      Descent.half_pull (localLabel y) (k + 1) (by omega : 2 ^ 640 ≤ y) (mem_filter.mp h).2
  · intro y h
    have lo := (mem_Ico.mp (mem_filter.mp h).1).1
    simpa only [ticket, hf y (by omega)] using
      Descent.triple_pull (localLabel y) k (by omega : 2 ^ 640 ≤ y) (mem_filter.mp h).2

private theorem flux_change (hf : After M F) (ha : M ≤ a) (hb : 2 ^ 640 ≤ a)
    (hd : 3 ^ k ∣ a) (hk : 92000 ≤ k + 1) :
    |net F (3 * a) (k + 1) - net F a k| ≤
      47000 / ((k : ℝ) + 1) ^ 2 + 1 / (a : ℝ) := by
  have hb' : 0 < a := lt_of_lt_of_le (by positivity) hb
  have h := pull hf ha hb k
  rw [← full_add F _ (by omega : 3 * a ≤ 6 * a) (by omega : 6 * a ≤ 9 * a),
    parts F (k + 1) (6 * a), ← partE_add F _ (by omega : 6 * a ≤ 9 * a) (by omega : 9 * a ≤ 18 * a),
    ← partO_add F _ (by omega : 2 * a ≤ 3 * a) (by omega)] at h
  have he : net F (3 * a) (k + 1) - net F a k =
      full F (k + 1) (3 * a) (6 * a) - full F k (3 * a) (6 * a) + defect F k a := by
    rw [net, net, parts F k, show 3 * (3 * a) = 9 * a by omega,
      show 6 * (3 * a) = 18 * a by omega, show 2 * (3 * a) = 6 * a by omega]
    linarith only [h]
  have hv : 3 ^ (k + 1) ∣ 3 * a := by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ hd
  have hh : 0 < 3 * a := by omega
  rw [he, show 6 * a = 2 * (3 * a) by omega]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · have hs := abs_sub_le_iff.mpr
      ⟨signed_upper F (Nat.le_succ k) hh hv, signed_lower F (Nat.le_succ k) hh hv⟩
    have hg := distance_bound hk (Nat.le_succ k) (by omega)
    rw [Nat.cast_succ] at hg
    exact hs.trans ((div_le_div_of_nonneg_right hg (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  · rw [abs_of_nonneg (defect_nn F k a)]
    exact defect_bound F hb' hd

noncomputable def current (F : ℕ → Prop) (t : ℕ) := net F (stretch t) (4999 + t)

private theorem spare (x : ℝ) (hx : 0 < x) :
    1 / x + 10000 / (3 * x) ≤ 10000 / x := by
  field_simp
  norm_num

private theorem current_step (hf : After M F) :
    ∀ᶠ t : ℕ in atTop, |current F (t + 1) - current F t| + reserve 0 (t + 1) ≤ reserve 0 t := by
  filter_upwards [stretch_top.eventually (eventually_ge_atTop M),
    eventually_ge_atTop 92000] with t ha ht
  have h := flux_change hf ha (stretch_big t) (stretch_dvd (by decide : 4999 ≤ 116999) t) (by omega)
  have hg := Descent.drop_price (4999 + (t:ℝ)) (add_pos_of_pos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : (0:ℝ) < stretch t := by exact_mod_cast stretch_pos t
  have hd := spare _ hp
  unfold current reserve
  rw [stretch_succ, ← Nat.add_assoc]
  push_cast at h ⊢
  have he : (t:ℝ) + 1 + 4999 = 4999 + t + 1 := by ring
  simp only [zero_add, he, add_comm (t:ℝ) 4999]
  simp only [div_eq_mul_inv] at h hg hd ⊢
  linarith only [h, hg, hd]

/-- The initial time can depend arbitrarily on the cutoff. -/
theorem current_limit (hf : After M F) : ∃ L, Tendsto (current F) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((current_step hf).and
    ((reserve_limit 0).eventually (gt_mem_nhds he)))
  refine ⟨n, fun t ht => ?_⟩
  have hd : |current F t - current F n| + reserve 0 t ≤ reserve 0 n := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      linarith only [abs_sub_le (current F (t + 1)) (current F t) (current F n),
        (hn t ht).1, ih]
  have hp : 0 ≤ reserve 0 t := by
    exact add_nonneg (div_nonneg (by norm_num)
      (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)))
      (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((le_add_of_nonneg_right hp).trans hd) (hn n le_rfl).2

end CollatzLocal.Narrow.TailDensity
end
