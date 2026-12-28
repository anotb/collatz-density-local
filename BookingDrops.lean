module

public import BookingDate

/-!
# Earlier first crossings

At a block where the inherited weight drops, the live parent has
a prefix that crosses for the first time. Group all such descendants
by first passage. Blocks excluded by the endpoint test pay zero.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Book

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t i j : ℕ}

private theorem block_receipt (a : Date N t j) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t) (hi' : i < j) :
    Receipt 80000000 N t (d i) (d (i+1))
      (drops A (stopped A α N t) t i) (0.376 * charge j i) := by
  classical
  have hj := a.index
  by_cases hr : reachable j i
  · let β := stopped A α N t
    let h := d (i+1) - d i
    let D := 2 * d (i+1) + hi (i+1)
    let q := nextQ i
    have hh : h ≤ q := Nat.sub_le_sub_right (d_le (by omega) (by omega)) _
    have he : q - h = curQ (i+1) := by
      unfold q h
      rw [next_add (by omega),Nat.add_sub_cancel]
    have hcount : d i + h = d (i+1) := Nat.add_sub_of_le (d_lt (by omega)).le
    have hk : d i + h ≤ horizon N t :=
      hcount.trans_le ((d_le (by omega : i+1 ≤ j+3) (by omega)).trans a.low)
    rw [charge,ite_eq_left hr, ← card_window (by omega : i < 256), ← hcount]
    unfold drops
    refine stage (D := D) hA ht (by omega) hh le_rfl hk (Subset.rfl : window i ⊆ window i) ?_
    intro u hu
    let V := (block i u.length).filter fun v => β (u ++ v) ≠ β u
    let p := fun v => (β u - β (u ++ v)) * scale *
      value t (i+1) (look (i+1)) (curQ (i+1)) (u ++ v)
    have hp : (∑ v ∈ V, p v) = ∑ v ∈ block i u.length, p v := by
      refine sum_subset (filter_subset _ _) ?_
      intro v hv hn
      have hn' : β (u ++ v) = β u := by
        by_contra he'
        exact hn (mem_filter.mpr ⟨hv,he'⟩)
      simp [p,hn']
    change (∑ v ∈ block i u.length, p v) ≤ _
    rw [← hp]
    split
    · have hf (v : BWord) (hv : v ∈ V) :
          v.length ≤ D ∧ ones v = h ∧ v.getLast? = some true ∧
          ∃ w, w <+: v ∧ w.getLast? = some true ∧ level N t i u.length ≤ Yv w := by
        obtain ⟨hm,hn⟩ := mem_filter.mp hv
        obtain ⟨ho,hl,hs⟩ := mem_block.mp hm
        rw [level_eq N t (family_shape hA (by omega) hu).1]
        have ha := dropped hA (by omega) hu hm hn
        exact ⟨(Nat.le_add_left _ _).trans (mem_window.mp hs).2,ho,hl,failed_prefix ha.1 ha.2⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (hits_credit (t := t) (u := u) hh hf) scale_pos.le)
      rw [mul_sum,he]
      refine sum_le_sum fun v hv => ?_
      have hm := mem_family.mpr ⟨u,hu,v,(mem_filter.mp hv).1,rfl⟩
      have hβ := stopped_weighted hA hα N t
      have hx : β u - β (u ++ v) ≤ 1 :=
        (sub_le_self _ (hβ (i+1) (by omega) _ hm).1).trans (hβ i (by omega) _ hu).2
      have hq' := q_look (by omega : i+1 ≤ 256)
      have hval := value_le_ref (by have := look_le (i+1); omega) hq' t (u ++ v)
      exact mul_le_mul (mul_le_of_le_one_left scale_pos.le hx) hval
        (value_nonneg _ _ _ _ _) scale_pos.le
    · rename_i hn
      have hz : V = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hm,hd⟩ := mem_filter.mp hv
        exact hn ⟨(dropped hA (by omega) hu hm hd).1,(family_shape hA (by omega) hu).2.2⟩
      rw [hz,sum_empty]
  have hz : drops A (stopped A α N t) t i = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have he := not_ne_iff.mp (fun hd => hr (a.earlier hA hi' hu hv (α := α) hd))
    rw [he, sub_self,zero_mul,zero_mul]
  rw [hz,charge,ite_eq_right hr,Nat.cast_zero,mul_zero]
  exact Receipt.empty _ _ _ _ _

theorem Date.early (a : Date N t j) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t) (hi : i ≤ j) :
    Receipt 80000000 N t (d 0) (d i)
      (booked A (stopped A α N t) t i) (0.376 * bill j i) := by
  induction i with
  | zero =>
    rw [booked,sum_range_zero,bill,Nat.cast_zero,mul_zero]
    exact Receipt.empty _ _ _ _ _
  | succ i ih =>
    have hj := a.index
    rw [show booked A (stopped A α N t) t (i+1) =
      booked A (stopped A α N t) t i + drops A (stopped A α N t) t i from sum_range_succ _ _,
      bill,Nat.cast_add,mul_add]
    exact (ih (by omega)).join (block_receipt a hA hα ht hi)
      (d_le (Nat.zero_le _) (by omega)) (d_lt (by omega)).le

#print axioms Date.early

end CollatzLocal.Narrow.Fourth.Book
end
