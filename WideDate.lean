module

public import WideStage

/-!
# The new date and the deterministic exclusion criterion
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Wide

open Finset CollatzPosDens.Level.FixedTime Five Active

open Book (stopped dropped failed_prefix)
variable {A : Finset BWord} {α : BWord → ℝ} {N t i j b : ℕ} {u v : BWord}

structure Date (N t j : ℕ) : Prop where
  level : 1194 ≤ crossingLevel N t
  index : j < 253
  low : d (j+3) ≤ horizon N t
  high : horizon N t ≤ d (j+4)

theorem horizon_le (N t : ℕ) :
    crossingLevel N t + 52000 ≤ clockGamma * horizon N t := by
  rw [mul_comm, ← div_le_iff₀ clockGamma_pos]
  exact Nat.le_ceil _

theorem date_exists (hL : 1194 ≤ crossingLevel N t) (hU : crossingLevel N t ≤ 149999994)
    (hb : b ≤ 252) (hd : 0.416 * (d (b+3) : ℝ) ≤ crossingLevel N t + 52000) :
    ∃ j ≥ b, Date N t j := by
  have ht : d (b+3) ≤ horizon N t := by
    have he := (mul_le_mul_of_nonneg_right clockGamma_bounds.2.le
      (Nat.cast_nonneg (d (b+3)))).trans (hd.trans (horizon_le N t))
    exact Nat.cast_le.mp (le_of_mul_le_mul_left he clockGamma_pos)
  have hu : horizon N t ≤ d 256 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ clockGamma_pos, Mid.final_date]
    push_cast
    linarith only [hU,clockGamma_bounds.1]
  have hex : ∃ j, b ≤ j ∧ horizon N t ≤ d (j+4) := ⟨252,hb,hu⟩
  let j := Nat.find hex
  obtain ⟨hl,hh⟩ : b ≤ j ∧ horizon N t ≤ d (j+4) := Nat.find_spec hex
  have hj : j ≤ 252 := Nat.find_min' hex ⟨hb,hu⟩
  refine ⟨j,hl,hL,by omega,?_,hh⟩
  rcases hl.eq_or_lt with he | he
  · rwa [← he]
  have hmin := Nat.find_min hex (show j - 1 < j by omega)
  rw [show j-1+4 = j+3 by omega] at hmin
  exact le_of_not_gt fun h => hmin ⟨by omega,h.le⟩

theorem Date.skip (a : Date N t j) :
    415 * (↑(d (j+3) - 1 : ℕ) : ℝ) ≤ 1000 * crossingLevel N t + 52000000 := by
  have hk : (horizon N t : ℝ) < (crossingLevel N t + 52000) / clockGamma + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [a.level]) clockGamma_pos.le)
  have hp : 1 ≤ d (j+3) := by
    have hh := d_le (Nat.zero_le (j+3)) (by have := a.index; omega)
    rw [start_dates.1] at hh
    omega
  have hm := mul_le_mul_of_nonneg_right clockGamma_bounds.1.le (Nat.cast_nonneg (d (j+3) - 1))
  rw [Nat.cast_sub hp,Nat.cast_one] at hm ⊢
  have ht := (le_div_iff₀ clockGamma_pos).mp
    (show (d (j+3) : ℝ) - 1 ≤ (crossingLevel N t + 52000) / clockGamma by
      linarith only [(show (d (j+3) : ℝ) ≤ horizon N t by exact_mod_cast a.low),hk])
  linarith only [ht,hm]

theorem Date.earlier (a : Date N t j) (hA : Seed A) (hi : i < j) (hu : u ∈ family A i)
    (hv : v ∈ block i u.length) (hd : stopped A α N t (u ++ v) ≠ stopped A α N t u) :
    reachable j i := by
  have hj := a.index
  have he := dropped hA (by omega) hu hv hd
  obtain ⟨w,⟨z,rfl⟩,_,hy⟩ := failed_prefix he.1 he.2
  have hmem : u ++ (w ++ z) ∈ family A (i+1) := mem_family.mpr ⟨u,hu,_,hv,rfl⟩
  obtain ⟨hc,_,hs⟩ := family_shape hA (by omega) hmem
  have h₁ : Yv (u ++ (w ++ z)) ≤ 0.416 * d (i+1) + Active.hi (i+1) := by
    have hh : ((u ++ (w ++ z)).length : ℝ) ≤ 2 * (d (i+1) : ℝ) + Active.hi (i+1) := by
      exact_mod_cast (mem_window.mp hs).2
    rw [Yv,hc]
    linarith only [hh,mul_le_mul_of_nonneg_left L3_gt.le (Nat.cast_nonneg (d (i+1)))]
  have h₂ : -Yv z ≤ 0.585 * (↑(d (i+1) - d i : ℕ) : ℝ) := by
    have hn := (mem_block.mp hv).1
    rw [ones_append] at hn
    have hb : (ones z : ℝ) ≤ (↑(d (i+1) - d i : ℕ) : ℝ) := by exact_mod_cast (by omega : ones z ≤ _)
    rw [Yv]
    linarith only [hb,mul_le_mul_of_nonneg_left L3_lt.le (Nat.cast_nonneg (ones z)),
      (show (ones z : ℝ) ≤ z.length by exact_mod_cast ones_le_length z)]
  rw [Yv_append,Yv_append w] at h₁
  unfold reachable
  exact_mod_cast (show 415 * (↑(d (j+3) - 1 : ℕ) : ℝ) ≤
    52000000 + 416 * (d (i+1) : ℝ) + 1000 * Active.hi (i+1) + 585 * (↑(d (i+1) - d i : ℕ) : ℝ)
    by linarith only [a.skip,hy,h₁,h₂])

#print axioms date_exists
#print axioms Date.earlier

end CollatzLocal.Narrow.Fourth.Wide
end
