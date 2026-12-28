module
public import D37NoiseCut
public import Level.Five.GateNarrowSelectCells
public import Level.Five.GateNarrowSelectFactor

/-! Separating the guarded head and the clock at the level of transforms.
The average over the eight clocks precedes the absolute value. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

def lastLaw (H : ℕ) (k : Fin 8) (i : ℕ) : ResidueGroup (1560-i) → ℝ :=
  refHead (1560-i) (endings H i k)

theorem concat_law {Q : ℕ} (u : BWord) (h : ones u ≤ Q) (V : Finset BWord)
    (hv : ∀ v ∈ V, ones u + ones v ≤ Q) (z : ResidueGroup Q) :
    (∑ v ∈ V, bT Q (Q-ones (u++v)) (u++v) (refDensity (Q-ones (u++v))) z) =
    bT Q (Q-ones u) u (refHead (Q-ones u) V) z := by
  unfold refHead headLaw
  rw [bT_sum u V (fun v => bT (Q-ones u) (Q-ones u-ones v) v
    (refDensity (Q-ones u-ones v)))]
  refine sum_congr rfl fun v hmem => ?_
  have hc := hv v hmem
  rw [ones_append,← Nat.sub_sub]
  rw [select_append u v (by omega : Q-ones u = Q-ones u-ones v + ones v)
    (by omega : Q = Q-ones u + ones u)]

def arm (d : Datum) (s : ℕ) (k : Fin 8) (i : ℕ) : Forecast :=
  fun y => Active.scale * headLaw 1560 (heads d s i) (lastLaw (d.h+s) k) y

variable {d : Datum} {s a n : ℕ}

theorem arm_sum (hd : validCell d) (hs : s ≤ 2000) (k : Fin 8) :
    (fun z => Active.scale * refHead 1560 (front d s k) z) =
    fun z => ∑ i ∈ range 1392, arm d s k i z := by
  have hl : 37 ≤ d.lo := (show 37 ≤ 188 by decide).trans hd.2.2.1
  funext z
  rw [refHead,headLaw,split_at hd hs k,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [arm,headLaw,mul_sum,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have ho := (heads_shape hu hl).2.1
  have hi' := mem_range.mp hi
  have hv (v : BWord) (hw : v ∈ endings (d.h+s) i k) : ones u + ones v ≤ 1560 := by
    rw [ho]
    exact (mem_filter.mp hw).2.2.trans (Calendar.first_bound k).1.le
  rw [concat_law u (by omega : ones u ≤ 1560) _ hv,ho]
  rfl

def freq (n : ℕ) {a : ℕ} (ξ : ResidueGroup a) : ResidueGroup n :=
  3^(n-a)*(ξ.val:ResidueGroup n)

def wave (H : ℕ) {a : ℕ} (ξ : ResidueGroup a) (i : ℕ) :=
  (1/8:ℂ) * ∑ k, afterHead 1560 H (lastLaw H k) (freq 1560 ξ) i

theorem arm_ft (hd : validCell d) (s : ℕ) (k : Fin 8) {i : ℕ} (hi : i ∈ range 1392)
    (ha : a ≤ n) (hn : n ≤ 1560) (ξ : ResidueGroup a) :
    lawFT (arm d s k i) (freq 1560 ξ) = lawFT (density d s i n) (freq n ξ) *
      afterHead 1560 (d.h+s) (lastLaw (d.h+s) k) (freq 1560 ξ) i := by
  have hl : 37 ≤ d.lo := (show 37 ≤ 188 by decide).trans hd.2.2.1
  have hset : heads d s i ⊆ allWords (d.h+s) := fun _ hw => mem_allWords.mpr (heads_shape hw hl).1
  have hc (w : BWord) (hw : w ∈ heads d s i) := (heads_shape hw hl).2.1
  rw [mem_range] at hi
  exact select_ft_one ha hn (by omega : i ≤ 1560) hset hc Active.scale (lastLaw (d.h+s) k) ξ

theorem live_ft (hd : validCell d) (hs : s ≤ 2000)
    (ha : a ≤ n) (hn : n ≤ 1560) (ξ : ResidueGroup a) :
    lawFT (live d s) (freq 1560 ξ) =
      ∑ i ∈ range 1392, lawFT (density d s i n) (freq n ξ) * wave (d.h+s) ξ i := by
  let g (k : Fin 8) (z : Z) := Active.scale * refHead 1560 (front d s k) z
  unfold live
  rw [select_ft_scale,lawFT_sum univ g]
  have he (k : Fin 8) : lawFT (g k) (freq 1560 ξ) =
      ∑ i ∈ range 1392, lawFT (density d s i n) (freq n ξ) *
        afterHead 1560 (d.h+s) (lastLaw (d.h+s) k) (freq 1560 ξ) i := by
    unfold g
    rw [arm_sum hd hs k,lawFT_sum (range 1392) (arm d s k)]
    exact sum_congr rfl fun i hi => arm_ft hd s k hi ha hn ξ
  simp only [he,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,mul_left_comm,wave]

#print axioms concat_law
#print axioms arm_sum
#print axioms arm_ft
#print axioms live_ft
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
