module

public import WideReceipt
import all BookingStage

/-!
# Paying a whole block after extending the horizon
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Wide

open Finset CollatzPosDens.Level.FixedTime Five Active

open Book (Alive hits level_eq off test integrate)

variable {A : Finset BWord} {I : Finset ℕ} {N t j D h q : ℕ}

open Classical in
theorem stage (hA : Seed A) (ht : 1 ≤ t) (hj : j < 253) (hh : h ≤ q)
    (hq : q ≤ nextQ j) (hk : d j + h ≤ horizon N t) (hI : I ⊆ window j)
    {f : BWord → ℝ}
    (hf : ∀ u ∈ family A j, f u ≤ if Alive N t u ∧ u.length ∈ I then
      scale * (∑ w ∈ hits N t j D h q u.length, Mid.credit t (q - ones w) (u ++ w)) else 0) :
    Receipt 80000000 N t (d j) (d j + h) (∑ u ∈ family A j, f u) (0.376 * I.card) := by
  let U := (family A j).filter fun u => Alive N t u ∧ u.length ∈ I
  let F := hits N t j D h q
  let P := U.biUnion fun u => (F u.length).image fun w => u ++ w
  let m (w : BWord) := d j + q - ones w
  have hd : q ≤ 80000000 := hq.trans (grid_data hj).1
  have hs : U ⊆ family A j := filter_subset _ _
  have hp : BPrefixFree U := fun a ha b hb => family_prefix hA (by omega) a (hs ha) b (hs hb)
  have hm (u : BWord) (hu : u ∈ U) (w : BWord) : m (u ++ w) = q - ones w := by
    simp only [m,ones_append,(family_shape hA (by omega) (hs hu)).1]
    omega
  have hc (S : ℕ) (w : BWord) (hw : w ∈ F S) :=
    (Mid.mem_tips.mp hw).2.2.1.trans hh
  have he (g : ℕ → BWord → ℝ) :
      (∑ v ∈ P, g (m v) v) =
        ∑ u ∈ U, ∑ w ∈ F u.length, g (q - ones w) (u ++ w) := by
    unfold P
    rw [seed_prefix_sum hp]
    exact sum_congr rfl fun u hu => sum_congr rfl fun w _ => by rw [hm u hu w]
  refine ⟨P,m,?_,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,im⟩ := mem_biUnion.mp hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp im
    obtain ⟨_,hfp,hcount,_⟩ := Mid.mem_tips.mp hw
    obtain ⟨ho,hl,_⟩ := family_shape hA (by omega) (hs hu)
    rw [level_eq N t ho] at hfp
    have hn : 0 < ones w := by
      obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp hfp.1
      rw [ones_append, show ones [true] = 1 by rfl]
      omega
    have hd₀ : 2044 ≤ ones u := by
      rw [ho, ← start_dates.1]
      exact d_le (Nat.zero_le _) (by omega)
    have hbd := hm u hu w
    have he' : ones (u ++ w) = d j + ones w := by rw [ones_append,ho]
    exact ⟨by omega,by omega,by omega, fun hv' =>
      reduce (mem_filter.mp hu).2.1 hd₀ hl hfp hv'
        (off hA hj (hs hu) ((hc _ _ hw).trans hq)) (by omega)⟩
  · rw [he (Mid.credit t)]
    refine (sum_le_sum hf).trans_eq ?_
    rw [← sum_filter,← mul_sum]
  intro g hg
  rw [he (fun i v => test t i g v)]
  exact integrate hA ht (by omega) hs (fun _ hu => (mem_filter.mp hu).2.2) hI
    (fun _ => Mid.tips_free _ _ _ _) hc hd hq hg

#print axioms stage

end CollatzLocal.Narrow.Fourth.Wide
end
