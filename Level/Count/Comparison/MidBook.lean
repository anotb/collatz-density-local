module

public import Level.Count.Main.Count
public import Level.Count.Comparison.ActiveFamily

/-!
# Booking by parent heights on the intermediate range

Test the walk at generation endpoints. At the first failed endpoint the
branch is set aside, with its own continuation forecast. The precise first
crossing will later be read inside this single block.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Mid

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t K i j : ℕ} {u v w : BWord}

def live (A : Finset BWord) (N t : ℕ) (w : BWord) : Prop :=
  ∀ i ≤ 256, ∀ u ∈ family A i, u <+: w → Yv u < clockLevel N t - 68

open Classical in
noncomputable def stop (A : Finset BWord) (α : BWord → ℝ) (N t : ℕ) (w : BWord) : ℝ :=
  if live A N t w then extendWeight A α w else 0

theorem live.prefix (h : live A N t w) (hp : u <+: w) : live A N t u :=
  fun i hi z hz hzu => h i hi z hz (hzu.trans hp)

private theorem prefix_eq (hp : BPrefixFree A) (hu : u ∈ A) (hv : v ∈ A)
    (hu' : u <+: w) (hv' : v <+: w) : u = v := by
  rcases List.prefix_or_prefix_of_prefix hu' hv' with h | h
  · exact hp _ hu _ hv h
  exact (hp _ hv _ hu h).symm

private theorem at_head (hA : Seed A) (hj : j ≤ 256) (hij : j ≤ i)
    (hu : u ∈ family A j) (hw : w ∈ family A i) (hp : w <+: u) : w = u := by
  obtain ⟨a,ha,ha'⟩ := family_head hA hij hw
  have he := prefix_eq (family_prefix hA hj) ha hu (ha'.trans hp) (List.prefix_refl _)
  subst a
  exact hp.eq_of_length (le_antisymm hp.length_le ha'.length_le)

theorem stop_seed (hA : Seed A) (hL : 322071 ≤ clockLevel N t) (α : BWord → ℝ)
    (u : BWord) (hu : u ∈ A) : stop A α N t u = α u := by
  have hh : live A N t u := by
    intro i _ w hw hp
    have hu₀ : u ∈ family A 0 := by rwa [family]
    rw [at_head hA (by decide : 0 ≤ 256) (Nat.zero_le i) hu₀ hw hp, Yv]
    have hlen : (u.length : ℝ) ≤ 4223 := by exact_mod_cast (hA u hu).2.2.2.1
    linarith only [hL, hlen, mul_nonneg (Nat.cast_nonneg (ones u)) (zero_lt_one.trans one_lt_L3).le]
  rw [stop, ite_eq_left hh, extendWeight_eq hA α hu (List.prefix_refl _)]

theorem live_child (hA : Seed A) (hj : j < 256)
    (hu : u ∈ family A j) (hv : v ∈ block j u.length)
    (hl : live A N t u) (hy : Yv (u ++ v) < clockLevel N t - 68) :
    live A N t (u ++ v) := by
  intro i hi w hw hp
  rcases lt_or_ge i (j+1) with h|h
  · obtain ⟨z,hz,hz'⟩ := family_head hA (Nat.le_of_lt_succ h) hu
    have he := prefix_eq (family_prefix hA hi) hw hz hp (hz'.trans (List.prefix_append _ _))
    rw [he]
    exact hl i hi z hz hz'
  have hm : u ++ v ∈ family A (j+1) := mem_family.mpr ⟨_,hu,_,hv,rfl⟩
  rw [at_head hA hj h hm hw hp]
  exact hy

theorem stop_weighted (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (N t : ℕ) : Weighted A (stop A α N t) := by
  intro j hj u hu
  rw [stop]
  split
  · exact extendWeight_weighted hA hα j hj u hu
  exact ⟨le_rfl,zero_le_one⟩

theorem stop_decreasing (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (N t : ℕ) : Decreasing A (stop A α N t) := by
  intro j hj u hu v hv
  by_cases h : live A N t (u ++ v)
  · rw [stop, ite_eq_left h, stop, ite_eq_left (h.prefix (List.prefix_append _ _)),
      extendWeight_inherited hA α j hj u hu v hv]
  rw [stop, ite_eq_right h]
  exact (stop_weighted hA hα N t j hj.le u hu).1

theorem dropped (hA : Seed A) (hj : j < 256) (hu : u ∈ family A j)
    (hv : v ∈ block j u.length) (hd : stop A α N t (u ++ v) ≠ stop A α N t u) :
    Yv u < clockLevel N t - 68 ∧ clockLevel N t - 68 ≤ Yv (u ++ v) := by
  have hl : live A N t u := by
    by_contra bad
    have hn : ¬ live A N t (u ++ v) := fun h => bad (h.prefix (List.prefix_append _ _))
    exact hd (by rw [stop, ite_eq_right hn, stop, ite_eq_right bad])
  refine ⟨hl j hj.le u hu (List.prefix_refl _), ?_⟩
  by_contra! bad
  apply hd
  rw [stop, ite_eq_left (live_child hA hj hu hv hl bad), stop, ite_eq_left hl,
    extendWeight_inherited hA α j hj u hu v hv]

end CollatzLocal.Narrow.Mid
end
