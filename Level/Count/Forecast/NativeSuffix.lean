module

public import Level.Count.Forecast.NativeDefs
public import Level.Count.Forecast.NativeClockDefs
public import Level.Count.Comparison.LateSeedLift
public import Level.Dyadic.Bin

/-!
# Exact clock survival and appending the last wait

The suffix contains the last one, so the free binomial row has u−1 bits.
A family of 1028-bit heads is prefix free, independently of its counts.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens.Level.FixedTime

def nativeRow (i u : ℕ) : Finset BWord :=
  ((allWords (u-1)).filter fun v => ones v = 2043-i).image fun v => v ++ [true]

def nativeSuffix (J : Finset ℕ) (i : ℕ) : Finset BWord := J.biUnion (nativeRow i)

private theorem row_length {i u : ℕ} (hu : 0 < u) {v : BWord}
    (hv : v ∈ nativeRow i u) : v.length = u := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
  rw [List.length_append, mem_allWords.mp (mem_filter.mp hw).1, List.length_singleton]
  omega

variable {J : Finset ℕ}

theorem nativeSuffix_shape (hJ : ∀ u ∈ J, 0 < u) {i : ℕ} (hi : i ≤ 519) {v : BWord}
    (hv : v ∈ nativeSuffix J i) :
    v.length ∈ J ∧ ones v = 2044 - i ∧ v.getLast? = some true := by
  rw [nativeSuffix, mem_biUnion] at hv
  obtain ⟨u,hu,hm⟩ := hv
  refine ⟨by rw [row_length (hJ _ hu) hm]; exact hu, ?_⟩
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
  rw [ones_append, (mem_filter.mp hw).2, show ones [true] = 1 by rfl,
    List.getLast?_append_of_ne_nil w (by simp : [true] ≠ [])]
  exact ⟨by omega, rfl⟩

theorem nativeSuffix_mass (hJ : ∀ u ∈ J, 0 < u) (i : ℕ) :
    bmass (nativeSuffix J i) = ∑ u ∈ J, (↑((u-1).choose (2043-i)) : ℝ) / 2^u := by
  have hd : Set.PairwiseDisjoint (↑J : Set ℕ) (nativeRow i) := by
    intro u hu v hv hne
    exact disjoint_left.mpr fun _ hau hav =>
      hne ((row_length (hJ _ hu) hau).symm.trans (row_length (hJ _ hv) hav))
  rw [bmass, nativeSuffix, sum_biUnion hd]
  refine sum_congr rfl fun u hu => ?_
  have hinj : Function.Injective (fun w : BWord => w ++ [true]) :=
    fun _ _ h => List.append_cancel_right h
  rw [sum_congr rfl (fun w hw => congrArg (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹)
      (row_length (hJ _ hu) hw)), sum_const, nsmul_eq_mul, nativeRow,
    card_image_of_injective _ hinj, Binary.bin_card, div_eq_mul_inv]

private theorem survival_aux (hJ : ∀ u ∈ J, 0 < u) {i : ℕ} (hi : i ≤ 519) :
    0 ≤ bmass (nativeSuffix J i) ∧ bmass (nativeSuffix J i) ≤ 1 := by
  refine ⟨by unfold bmass; positivity, bmass_le_one (seed_prefix_free (k := 2044-i) ?_)⟩
  exact fun v hv => (nativeSuffix_shape hJ (v := v) hi hv).2

private theorem window_pos : ∀ u ∈ Icc (3060 : ℕ) 3195, 0 < u := by
  intro u hu
  exact lt_of_lt_of_le (by decide) (mem_Icc.mp hu).1

theorem nativeSurvival_bounds {i : ℕ} (hi : i ≤ 519) :
    0 ≤ nativeSurvival i ∧ nativeSurvival i ≤ 1 := by
  have h := survival_aux window_pos hi
  rw [nativeSuffix_mass window_pos] at h
  exact h

private theorem initial_aux {P Y : Finset BWord} (hp : NativePrep P)
    (hJ : ∀ u ∈ J, 0 < u)
    (hyp : ∀ w ∈ P, ∀ v : BWord, v.length ∈ J → ones v = 2044 - ones w →
      v.getLast? = some true → w ++ v ∈ Y) :
    (∑ w ∈ P, (∑ u ∈ J, (↑((u-1).choose (2043-ones w)) : ℝ) / 2^u) / 2^1028) ≤ bmass Y := by
  have hf : BPrefixFree P := by
    rintro w hw v hv ⟨z,rfl⟩
    have h := (hp _ hv).1
    rw [List.length_append, (hp w hw).1] at h
    rw [List.length_eq_zero_iff.mp (by omega : z.length = 0), List.append_nil]
  let V (w : BWord) := nativeSuffix J (ones w)
  have hsub : P.biUnion (fun w => (V w).image (fun v => w ++ v)) ⊆ Y := by
    intro z hz
    obtain ⟨w,hw,hm⟩ := mem_biUnion.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    obtain ⟨hs,ho,he⟩ := nativeSuffix_shape hJ (v := v) (hp w hw).2.2.1 hv
    exact hyp w hw v hs ho he
  unfold bmass
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [seed_prefix_sum hf V]
  refine sum_le_sum fun w hw => ?_
  rw [← nativeSuffix_mass hJ, bmass, sum_div]
  refine sum_le_sum fun v _ => ?_
  rw [List.length_append, (hp w hw).1, pow_add, mul_inv, div_eq_mul_inv, mul_comm]

theorem nativeInitial_lower {P : Finset BWord} (hp : NativePrep P) :
    (∑ w ∈ P, nativeSurvival (ones w) / 2 ^ 1028) ≤ bmass (nativeInitial P) := by
  refine initial_aux (Y := nativeInitial P) hp window_pos ?_
  intro w hw v hs ho he
  have hl := (hp w hw).1
  have hi := (hp w hw).2.2.1
  have ha := mem_Icc.mp hs
  have hn : v ≠ [] := by rintro rfl; simp at he
  have ht : (w ++ v).take 1028 = w := by rw [← hl, List.take_left]
  rw [mem_nativeInitial, List.length_append, hl, ones_append, ho,
    List.getLast?_append_of_ne_nil w hn, ht]
  exact ⟨by omega, by omega, he, by omega, hw⟩

end CollatzLocal.Narrow
end
