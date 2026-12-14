module

public import Level.Count.Comparison.ActiveDefs
public import Level.Count.Comparison.LateSeedLift

/-!
# Active branches and unique prefixes

The next clock restriction is a family of suffixes determined by the
parent's duration. Each decomposition below uses prefix-freeness at
the prescribed odd count, also when the durations vary.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {A : Finset BWord} {α : BWord → ℝ} {i j n S : ℕ} {u v w : BWord}

theorem mem_block :
    v ∈ block j S ↔ ones v = d (j + 1) - d j ∧ v.getLast? = some true ∧
      S + v.length ∈ window (j + 1) := by
  rw [block, mem_filter, mem_wordsUpTo]
  exact and_iff_right_of_imp fun h => (Nat.le_add_left _ S).trans (mem_window.mp h.2.2).2

theorem mem_family :
    w ∈ family A (j + 1) ↔ ∃ u ∈ family A j, ∃ v ∈ block j u.length, u ++ v = w := by
  simp only [family, mem_biUnion, mem_image]

theorem mem_tails :
    w ∈ tails j (n + 1) S ↔ ∃ u ∈ tails j n S,
      ∃ v ∈ block (j + n) (S + u.length), u ++ v = w := by
  simp only [tails, mem_biUnion, mem_image]

theorem family_shape (hA : Seed A) (hj : j ≤ 256) (hw : w ∈ family A j) :
    ones w = d j ∧ w.getLast? = some true ∧ w.length ∈ window j := by
  induction j generalizing w with
  | zero =>
    rw [family] at hw
    obtain ⟨h₀, h₁, h₂, h₃, _⟩ := hA w hw
    obtain ⟨hd, _, _, _, hl, _, _, hh, _⟩ := start_dates
    rw [mem_window, hd, hl, hh]
    exact ⟨h₀, h₁, by omega, by omega⟩
  | succ j ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_family.mp hw
    obtain ⟨ho, ht, hs⟩ := mem_block.mp hv
    have hn : v ≠ [] := by rintro rfl; simp at ht
    have hp := (ih (by omega) hu).1
    have hlt := (grid hj).lt
    rw [ones_append, hp, ho, List.getLast?_append_of_ne_nil u hn, List.length_append]
    exact ⟨Nat.add_sub_of_le hlt.le, ht, hs⟩

theorem family_prefix (hA : Seed A) (hj : j ≤ 256) : BPrefixFree (family A j) :=
  seed_prefix_free (k := d j) fun _ hw =>
    ⟨(family_shape hA hj hw).1, (family_shape hA hj hw).2.1⟩

theorem family_head (_hA : Seed A) (hij : i ≤ j) (hw : w ∈ family A j) :
    ∃ u ∈ family A i, u <+: w := by
  induction j, hij using Nat.le_induction generalizing w with
  | base => exact ⟨w, hw, List.prefix_refl _⟩
  | succ j _ ih =>
    obtain ⟨u, hu, v, _, rfl⟩ := mem_family.mp hw
    obtain ⟨z, hz, hzu⟩ := ih hu
    exact ⟨z, hz, hzu.trans (List.prefix_append _ _)⟩

theorem tails_count (hj : j + n ≤ 259) (hv : v ∈ tails j n S) :
    ones v = d (j + n) - d j := by
  induction n generalizing v with
  | zero => simp only [tails, mem_singleton] at hv; simp [hv]
  | succ n ih =>
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_tails.mp hv
    rw [ones_append, ih (by omega) hu, (mem_block.mp hw).1]
    have h₁ := d_le (Nat.le_add_right j n) (by omega)
    have h₂ := d_lt (j := j + n) (by omega)
    change d (j + n) - d j + (d (j + n + 1) - d (j + n)) = d (j + n + 1) - d j
    omega

theorem tails_last (hv : v ∈ tails j (n + 1) S) :
    v.getLast? = some true ∧ S + v.length ∈ window (j + n + 1) := by
  obtain ⟨u, _, w, hw, rfl⟩ := mem_tails.mp hv
  obtain ⟨_, ht, hs⟩ := mem_block.mp hw
  have hn : w ≠ [] := by rintro rfl; simp at ht
  rw [List.getLast?_append_of_ne_nil u hn, List.length_append, ← Nat.add_assoc]
  exact ⟨ht, hs⟩

theorem tails_prefix (hj : j + n ≤ 259) (S : ℕ) : BPrefixFree (tails j n S) := by
  cases n with
  | zero =>
    intro u hu v hv _
    simp only [tails, mem_singleton] at hu hv
    exact hu.trans hv.symm
  | succ n =>
    exact seed_prefix_free (k := d (j+(n + 1)) - d j) fun _ hv =>
      ⟨tails_count hj hv, (tails_last hv).1⟩

theorem family_sum (hA : Seed A) (hj : j ≤ 256) {β : Type*} [AddCommMonoid β] (f : BWord → β) :
    ∑ w ∈ family A (j + 1), f w = ∑ u ∈ family A j, ∑ v ∈ block j u.length, f (u ++ v) := by
  rw [family]
  exact seed_prefix_sum (family_prefix hA hj) (fun u => block j u.length) f

theorem tails_sum (hj : j + n ≤ 259) (S : ℕ) {β : Type*} [AddCommMonoid β] (f : BWord → β) :
    ∑ w ∈ tails j (n + 1) S, f w =
      ∑ u ∈ tails j n S, ∑ v ∈ block (j + n) (S + u.length), f (u ++ v) := by
  rw [tails]
  exact seed_prefix_sum (tails_prefix hj S) (fun u => block (j + n) (S + u.length)) f

theorem family_sum_add (hA : Seed A) (hj : j + n ≤ 256) {β : Type*} [AddCommMonoid β]
    (f : BWord → β) :
    ∑ w ∈ family A (j + n), f w =
      ∑ u ∈ family A j, ∑ v ∈ tails j n u.length, f (u ++ v) := by
  induction n generalizing f with
  | zero => simp [tails]
  | succ n ih =>
    rw [Nat.add_succ, family_sum hA (by omega), ih (by omega)]
    refine sum_congr rfl fun u _ => ?_
    rw [tails_sum (by omega)]
    simp only [List.length_append, List.append_assoc]

theorem tails_front (hj : j + n ≤ 259) (S : ℕ) {β : Type*} [AddCommMonoid β]
    (f : BWord → β) :
    ∑ w ∈ tails j (n + 1) S, f w =
      ∑ u ∈ block j S, ∑ v ∈ tails (j + 1) n (S + u.length), f (u ++ v) := by
  induction n generalizing f with
  | zero => rw [tails_sum hj]; simp [tails]
  | succ n ih =>
    rw [tails_sum hj, ih (by omega)]
    refine sum_congr rfl fun u _ => ?_
    rw [tails_sum (by omega : j + 1 + n ≤ 259)]
    simp only [List.length_append, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 n]

theorem extendWeight_eq (hA : Seed A) (α : BWord → ℝ) (hu : u ∈ A) (h : u <+: w) :
    extendWeight A α w = α u := by
  have hp : BPrefixFree A := by simpa [family] using family_prefix hA (j := 0) (by decide)
  rw [extendWeight, sum_eq_single_of_mem u (mem_filter.mpr ⟨hu,h⟩)]
  intro z hz hne
  obtain ⟨hz, hzw⟩ := mem_filter.mp hz
  rcases List.prefix_or_prefix_of_prefix hzw h with he | he
  · exact (hne (hp z hz u hu he)).elim
  exact (hne (hp u hu z hz he).symm).elim

theorem extendWeight_inherited (hA : Seed A) (α : BWord → ℝ) : Inherited A (extendWeight A α) := by
  intro j _ u hu v _
  obtain ⟨w, hw, hw'⟩ := family_head hA (Nat.zero_le _) hu
  rw [family] at hw
  rw [extendWeight_eq hA α hw (hw'.trans (List.prefix_append _ _)), extendWeight_eq hA α hw hw']

theorem extendWeight_weighted (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) :
    Weighted A (extendWeight A α) := by
  intro j _ u hu
  obtain ⟨w, hw, hw'⟩ := family_head hA (Nat.zero_le _) hu
  rw [family] at hw
  rw [extendWeight_eq hA α hw hw']
  exact hα w hw

theorem inherited_decreasing (hα : Inherited A α) : Decreasing A α :=
  fun j hj u hu v hv => (hα j hj u hu v hv).le

theorem weight_tails (hα : Decreasing A α) (hj : j + n ≤ 256) (hu : u ∈ family A j)
    (hv : v ∈ tails j n u.length) : u ++ v ∈ family A (j + n) ∧ α (u ++ v) ≤ α u := by
  induction n generalizing v with
  | zero =>
    rw [tails, mem_singleton] at hv
    simpa [hv] using hu
  | succ n ih =>
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_tails.mp hv
    obtain ⟨hm, hl⟩ := ih (by omega) hz
    have hw' : w ∈ block (j + n) (u ++ z).length := by rwa [List.length_append]
    rw [← List.append_assoc, Nat.add_succ]
    exact ⟨mem_family.mpr ⟨_,hm,_,hw',rfl⟩, (hα _ (by omega) _ hm _ hw').trans hl⟩

end CollatzLocal.Narrow.Active
end
