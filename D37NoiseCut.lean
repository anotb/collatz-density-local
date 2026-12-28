module
public import D37NoiseCell
public import D37NoiseCylinder

/-! Exact disjoint decomposition into guarded heads and dated bit windows.
The count on the left of the cut determines the remaining window. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

variable {d : Datum} {s i : ℕ}

def endings (H i : ℕ) (k : Fin 8) :=
  (allWords ((Calendar.first k).date-H)).filter fun v =>
    (Calendar.first k).low ≤ i+ones v ∧ i+ones v ≤ (Calendar.first k).high

def part (d : Datum) (s i : ℕ) (k : Fin 8) :=
  (heads d s i).biUnion fun u => (endings (d.h+s) i k).image fun v => u++v

theorem first_range : ∀ k, 2665 ≤ (Calendar.first k).date ∧
    (Calendar.first k).high < 1392 := by decide +kernel

theorem cut_forward (hd : d.h = 616) (hs : s ≤ 2000) (k : Fin 8) :
    front d s k ⊆ (range 1392).biUnion (fun i => part d s i k) := by
  classical
  intro w hw
  obtain ⟨u,hu,him⟩ := mem_biUnion.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp him
  obtain ⟨hv,⟨h1,h2⟩,h3⟩ := mem_filter.mp hv
  have hv' : v.length = (Calendar.first k).date-d.h := mem_allWords.mp hv
  obtain ⟨ht,hb⟩ := first_range k
  have hc : ones (v.take s)+ones (v.drop s) = ones v := by
    rw [← ones_append,List.take_append_drop]
  let j := ones u + ones (v.take s)
  have hj : j < 1392 := by unfold j; omega
  have hp : u++v.take s ∈ heads d s j :=
    mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨v.take s,mem_filter.mpr
      ⟨mem_allWords.mpr (by rw [List.length_take,min_eq_left (by omega : s ≤ v.length)]),
        ⟨le_rfl,le_rfl⟩,h3⟩,rfl⟩⟩
  refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_biUnion.mpr ⟨_,hp,mem_image.mpr
    ⟨v.drop s,mem_filter.mpr ⟨mem_allWords.mpr ?_,?_⟩,?_⟩⟩⟩
  · rw [List.length_drop]; omega
  · unfold j; omega
  rw [List.append_assoc,List.take_append_drop]

theorem cut_back (hd : d.h = 616) (hs : s ≤ 2000) (k : Fin 8) (i : ℕ) :
    part d s i k ⊆ front d s k := by
  classical
  intro w hw
  obtain ⟨p,hp,him⟩ := mem_biUnion.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp him
  obtain ⟨u,hu,him⟩ := mem_biUnion.mp hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp him
  obtain ⟨ha,⟨hl,hr⟩,hsafe⟩ := mem_filter.mp ha
  obtain ⟨hv,minv,maxv⟩ := mem_filter.mp hv
  rw [mem_allWords] at ha hv
  have ht := (first_range k).1
  refine mem_biUnion.mpr ⟨u,hu,mem_image.mpr
    ⟨a++v,mem_filter.mpr ⟨mem_allWords.mpr ?_,?_,?_⟩,(List.append_assoc ..).symm⟩⟩
  · rw [List.length_append,rest]; omega
  · rw [ones_append]; omega
  rw [← ha,List.take_left]
  exact hsafe

theorem no_overlap (hd : 37 ≤ d.lo) (s : ℕ) (k : Fin 8) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (part d s i k) (part d s j k) := by
  refine disjoint_left.mpr fun w hw hw' => ?_
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp hw
  obtain ⟨v,_,hv⟩ := mem_image.mp h
  obtain ⟨u',hu',h⟩ := mem_biUnion.mp hw'
  obtain ⟨v',_,hv'⟩ := mem_image.mp h
  obtain ⟨hl,hi,_⟩ := heads_shape hu hd
  obtain ⟨hl',hj,_⟩ := heads_shape hu' hd
  obtain ⟨e,_⟩ := List.append_inj (hv.trans hv'.symm) (hl.trans hl'.symm)
  exact hij (hi.symm.trans ((congrArg ones e).trans hj))

theorem split_at (hd : validCell d) (hs : s ≤ 2000) (k : Fin 8)
    {α : Type*} [AddCommMonoid α] (f : BWord → α) :
    ∑ w ∈ front d s k, f w =
      ∑ i ∈ range 1392, ∑ u ∈ heads d s i, ∑ v ∈ endings (d.h+s) i k, f (u++v) := by
  have hl : 37 ≤ d.lo := (show 37 ≤ 188 by decide).trans hd.2.2.1
  have he : front d s k = (range 1392).biUnion (fun i => part d s i k) :=
    Subset.antisymm (cut_forward hd.1 hs k) (biUnion_subset.mpr fun i _ => cut_back hd.1 hs k i)
  rw [he,sum_biUnion (fun _ _ _ _ hij => no_overlap hl s k hij)]
  refine sum_congr rfl fun i _ => ?_
  have hp : BPrefixFree (heads d s i) := bPrefixFree_of_length (n:=d.h+s)
    (fun _ hw => (heads_shape hw hl).1)
  exact seed_prefix_sum hp (fun _ => endings (d.h+s) i k) f

#print axioms cut_forward
#print axioms cut_back
#print axioms no_overlap
#print axioms split_at
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
