module

public import Level.Count.Comparison.MidFrame
public import Level.Count.Comparison.MidBook
public import Level.Count.Comparison.ActiveLaw

/-!
# Counting a booked block

The clock at d(j + 1) identifies the blocks to book. Only their prefixes
through the first crossing are needed. The unrestricted trit depth for
this calculation is d(j + 4) - d(j).
-/

@[expose] public section
namespace CollatzLocal.Narrow.Mid

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t K i j D h q : ℕ} {u v w : BWord}

private theorem drop_height (a : Input A N t) (hj : j < 253) (hu : u ∈ family A j)
    (hv : v ∈ block j u.length) (hd : stop A α N t (u ++ v) ≠ stop A α N t u) :
    Yv u < clockLevel N t - 68 ∧ level N t (d j) u.length ≤ Yv v := by
  have he := (family_shape a.seed (by omega) hu).1
  obtain ⟨hl,hh⟩ := dropped a.seed (by omega) hu hv hd
  rw [level_eq N t he]
  rw [Yv_append] at hh
  exact ⟨hl, by linarith only [hh]⟩

theorem Input.drop_bound (a : Input A N t) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (hj : j < 253) (hb : clockGamma * d (j + 1) ≤ clockLevel N t + 70382) :
    drops A (stop A α N t) t j ≤ 0.00001 := by
  let β := stop A α N t
  let h := d (j + 1) - d j
  let D := 2 * d (j + 1) + hi (j + 1)
  let q := nextQ j
  have hd : d (j + 1) < d (j + 4) := lt_of_lt_of_le (d_lt (by omega : j + 1 < 259))
    (d_le (show j + 1 + 1 ≤ j + 4 by omega) (by omega))
  have ht := (grid (by omega : j < 256)).lt
  have hh : h < q := by unfold h q nextQ; omega
  have he : q - h = curQ (j + 1) := by
    unfold q h
    rw [next_add (by omega), Nat.add_sub_cancel]
  have hb' : clockGamma * ((d j : ℝ) + h) ≤ clockLevel N t + 70382 := by
    rw [← Nat.cast_add, show d j + h = d (j + 1) by unfold h; omega]
    exact hb
  unfold drops
  refine a.stage (D := D) hj hh.le le_rfl hb' ?_
  intro u hu
  let V := (block j u.length).filter fun v => β (u ++ v) ≠ β u
  let p := fun v => (β u - β (u ++ v)) * scale *
    value t (j + 1) (look (j + 1)) (curQ (j + 1)) (u ++ v)
  have hp : (∑ v ∈ V, p v) = ∑ v ∈ block j u.length, p v := by
    refine sum_subset (filter_subset _ _) ?_
    intro v hv hn
    have hn' : β (u ++ v) = β u := by
      by_contra he'
      exact hn (mem_filter.mpr ⟨hv,he'⟩)
    simp [p,hn']
  change (∑ v ∈ block j u.length, p v) ≤ _
  rw [← hp]
  split
  · have hf (v : BWord) (hv : v ∈ V) :
        v.length ≤ D ∧ ones v = h ∧ v.getLast? = some true ∧ level N t (d j) u.length ≤ Yv v ∧
        (h < q ∨ 64 < ovs v (level N t (d j) u.length)) := by
      obtain ⟨hm,hn⟩ := mem_filter.mp hv
      obtain ⟨ho,hl,hs⟩ := mem_block.mp hm
      exact ⟨(Nat.le_add_left _ _).trans (mem_window.mp hs).2,ho,hl,
        (drop_height a hj hu hm hn).2,.inl hh⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (crossing_le (t := t) (u := u) hh.le hf) scale_pos.le)
    rw [mul_sum,he]
    refine sum_le_sum fun v hv => ?_
    have hm := mem_family.mpr ⟨u,hu,v,(mem_filter.mp hv).1,rfl⟩
    have hβ := stop_weighted a.seed hα N t
    have hx : β u - β (u ++ v) ≤ 1 :=
      (sub_le_self _ (hβ (j + 1) (by omega) _ hm).1).trans (hβ j (by omega) _ hu).2
    have hq' := q_look (by omega : j + 1 ≤ 256)
    have hval := value_le_ref (by have := look_le (j + 1); omega) hq' t (u ++ v)
    exact mul_le_mul (mul_le_of_le_one_left scale_pos.le hx) hval
      (value_nonneg _ _ _ _ _) scale_pos.le
  · rename_i hn
    have hz : V = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      exact hn (drop_height a hj hu (mem_filter.mp hv).1 (mem_filter.mp hv).2).1
    rw [hz,sum_empty]

theorem Input.book_bound (a : Input A N t) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (hj : j < 253) (hl : d (j + 3) ≤ K) (hK : clockGamma * K ≤ clockLevel N t + 70382) :
    booked A (stop A α N t) t j ≤ 0.00252 := by
  unfold booked
  calc
    _ ≤ ∑ _i ∈ range j, (0.00001 : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hd := (d_le (show i + 1 ≤ j + 3 by omega) (by omega)).trans hl
      exact a.drop_bound hα (by omega) ((mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hd) clockGamma_pos.le).trans hK)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have hh : (j : ℝ) ≤ 252 := by exact_mod_cast (by omega : j ≤ 252)
      linarith only [hh]

end CollatzLocal.Narrow.Mid
end
