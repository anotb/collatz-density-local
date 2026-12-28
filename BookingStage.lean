module

public import BookingIntegration
import all Level.Five.GateNarrowMidBranch

/-!
# Grouping a forecast by first passage in one block

Take the entire family of possible first passages at each live parent.
The suffix can end at the very last predicted odd departure. Only
the true remaining trit precision is used for the credit.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Book

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A V : Finset BWord} {I : Finset ℕ} {N t i j D h q : ℕ} {u v w : BWord}

noncomputable def level (N t j S : ℕ) :=
  crossingLevel N t - ((S : ℝ) - (d j : ℝ) * L3)

noncomputable def hits (N t j D h q S : ℕ) :=
  Mid.tips (level N t j S) D h (q+1)

theorem level_eq (N t : ℕ) (hu : ones u = d j) :
    level N t j u.length = crossingLevel N t - Yv u := by rw [level,Yv,hu]

theorem hits_credit {ℓ : ℝ} (hh : h ≤ q)
    (hf : ∀ v ∈ V, v.length ≤ D ∧ ones v = h ∧ v.getLast? = some true ∧
      ∃ w, w <+: v ∧ w.getLast? = some true ∧ ℓ ≤ Yv w) :
    (∑ v ∈ V, Mid.credit t (q-h) (u ++ v)) ≤
      ∑ w ∈ Mid.tips ℓ D h (q+1), Mid.credit t (q - ones w) (u ++ w) := by
  classical
  have hp : BPrefixFree V := Mid.end_free (h := h) fun v hv =>
    ⟨(hf v hv).2.1, (hf v hv).2.2.1⟩
  have hc (v : BWord) (hv : v ∈ V) : ones v ≤ q := (hf v hv).2.1.trans_le hh
  calc
    _ ≤ ∑ v ∈ V, ∑ w ∈ Mid.tips ℓ D h (q+1),
        if w <+: v then Mid.credit t (q - ones v) (u ++ v) else 0 := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hD,hv',_,p,hp',hl,hy⟩ := hf v hv
      have hn : ones p ≤ h := by
        obtain ⟨a, rfl⟩ := hp'
        rw [ones_append] at hv'
        omega
      obtain ⟨w,hw,hw'⟩ := Mid.tip_exists (q := q+1) (show ones p ≤ q + 1 by omega)
        (hp'.length_le.trans hD) rfl hl hy (.inl (by omega))
      obtain ⟨ha,hb,hd,he⟩ := Mid.mem_tips.mp hw
      have hm : w ∈ Mid.tips ℓ D h (q+1) := Mid.mem_tips.mpr ⟨ha,hb,hd.trans hn,he⟩
      refine le_trans ?_ (single_le_sum (f := fun w : BWord =>
        if w <+: v then Mid.credit t (q - ones v) (u ++ v) else 0)
          (fun _ _ => by
            split
            · exact Mid.credit_nonneg _ _ _
            exact le_rfl) hm)
      rw [ite_eq_left (hw'.trans hp'),hv']
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun w _ => ?_
      rw [← sum_filter]
      exact Mid.branch_le hp hc

private theorem off (hA : Seed A) (hj : j < 253) (hu : u ∈ family A j)
    (hw : ones w ≤ nextQ j) : (boff (u ++ w) : ℝ) ≤ 63 / 64 := by
  obtain ⟨ho,_,hs⟩ := family_shape hA (by omega) hu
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
  linarith only [hp,(family_offset hA (by omega) hu).2]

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

#print axioms hits_credit
#print axioms stage

end CollatzLocal.Narrow.Fourth.Book
end

