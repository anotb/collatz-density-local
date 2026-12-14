module

public import Level.Count.Comparison.MidInput
public import Level.Count.Comparison.MidRate
public import Level.Count.Comparison.Ref
public import Level.Count.Comparison.ActiveGrid
public import Level.Count.Comparison.ActiveFamily

/-!
# Uniform price at an intermediate forecast date

Both a booked block and a final test use the same bound. The
permitted count controls the offset and the precision needed
for the parent histogram.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Mid

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t K i j D h q : ℕ} {u v w : BWord}

structure Input (A : Finset BWord) (N t : ℕ) : Prop where
  seed : Seed A
  Npos : 0 < N
  tpos : 0 < t
  lower : 322071 ≤ clockLevel N t
  fail : ¬ VisitPack N t
  strip : ∀ j ≤ 256, ∀ u ∈ family A j, 59 / 64 ≤ (boff u : ℝ) ∧
    (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 78

theorem Input.off (a : Input A N t) (hj : j < 253) (hu : u ∈ family A j)
    (hw : ones w ≤ nextQ j) : (boff (u ++ w) : ℝ) ≤ 0.95 := by
  obtain ⟨ho,_,hs⟩ := family_shape a.seed (by omega) hu
  have hb : (boff w : ℝ) ≤ 3 ^ ones w :=
    ((boff_count_bound w).trans (sub_le_self _ zero_le_one)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hp : (bwt u : ℝ) * (boff w : ℝ) ≤ 1 / 2 ^ 77 := by
    refine (mul_le_mul_of_nonneg_left hb (Rat.cast_nonneg.mpr (bwt_pos _).le)).trans ?_
    rw [mul_comm, bwt, ho]
    push_cast
    rw [← mul_div_assoc, ← pow_add]
    exact packing (by omega) hw hs
  rw [boff_append, Rat.cast_add, Rat.cast_mul]
  linarith only [hp,(a.strip j (by omega) u hu).2]

theorem Input.stage (a : Input A N t) (hj : j < 253) (hh : h ≤ q) (hq : q ≤ nextQ j)
    (hb : clockGamma * ((d j : ℝ) + h) ≤ clockLevel N t + 70382)
    {f : BWord → ℝ}
    (hf : ∀ u ∈ family A j, f u ≤ if Yv u < clockLevel N t - 68 then
      scale * (∑ w ∈ hit N t (d j) D h q u, credit t (q - ones w) (u ++ w)) else 0) :
    (∑ u ∈ family A j, f u) ≤ 0.00001 := by
  let U := (family A j).filter fun u => Yv u < clockLevel N t - 68
  have hq' : q ≤ 400000000 := by
    have htop := d_le (i := j+4) (j := 256) (by omega) (by decide)
    rw [final_date] at htop
    unfold nextQ at hq
    omega
  have hu (u : BWord) (hu : u ∈ U) :
      ones u = d j ∧ u.length ∈ window j ∧ Yv u < clockLevel N t - 68 := by
    obtain ⟨hu,hl⟩ := mem_filter.mp hu
    obtain ⟨ho,_,hs⟩ := family_shape a.seed (by omega) hu
    exact ⟨ho,hs,hl⟩
  have hp : BPrefixFree U :=
    fun u hu v hv => family_prefix a.seed (by omega : j ≤ 256) u
      (mem_filter.mp hu).1 v (mem_filter.mp hv).1
  have hs (S : ℕ) (hS : S ∈ window j) :
      Spaced q (1 / (3 * 2 ^ 65)) t (U.filter fun u => u.length = S) := by
    refine strip_spaced (b := 59 / 64) (a := 1 / 2 ^ 67 + 1 / 2 ^ 78)
      (S := S) (d := d j) a.tpos (by positivity) ?_ ?_
    · intro w hw
      obtain ⟨hm,he⟩ := mem_filter.mp hw
      obtain ⟨hl,hh'⟩ := a.strip j (by omega) w (mem_filter.mp hm).1
      exact ⟨he,(hu _ hm).1,hl,by linarith only [hh']⟩
    linarith only [packing (by omega) hq hS]
  refine (sum_le_sum hf).trans ?_
  rw [← sum_filter, ← mul_sum]
  exact hit_bound a.Npos a.tpos a.lower a.fail (fun _ hm => refDensity_sq (hm.trans hq'))
    hh hb hp hu (fun _ hm _ hw => a.off hj (mem_filter.mp hm).1 (hw.trans (hh.trans hq)))
    (grid_extra (by omega : j < 256)).1 hs

end CollatzLocal.Narrow.Mid
end
