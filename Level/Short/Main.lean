module

public import Level.Schedules.Bridge
public import Level.Clock.Count
public import Level.Short.Low

/-!
# Counting an entire layer of the inverse tree

The routing bound leaves few enough exceptions that many vertices of a
single layer lead to good seeds. Their inverse images are disjoint, so the
normalized counts can be added before taking a single integer part.
-/

@[expose] public section
namespace CollatzLocal.Gate.Fine

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Five

private theorem uncharge {q : ℕ} (hq : q = 99652) {σ : Sched} (hi : Initial σ)
    (t : ℕ) (hc : 0.62 ≤ Initial.charge σ q (t : ResidueGroup q)) :
    0.62 + 0.18 * (∑ w ∈ σ.fam 0, rawTerm t w) ≤ ∑ w ∈ σ.fam 1, rawTerm t w := by
  have hw₁ : ∀ w ∈ σ.fam 1, ones w ≤ q :=
    fun _ hw => (hi.second_counts hw).2.2.trans hq.ge
  have hw₀ : ∀ w ∈ σ.fam 0, ones w ≤ q :=
    fun _ hw => (hi.first_shape hw).2.2.1.trans (by omega)
  rw [Initial.charge, groupMass_cast hw₁, groupMass_cast hw₀] at hc
  exact le_sub_iff_add_le.mp hc

theorem seed_of_precision {q : ℕ} (hq : q = 99652) :
    ∃ (U : Finset ℕ) (j : ℕ), 2 ^ (1770334 : ℕ) ≤ U.card ∧
      ∀ u ∈ U, collatzAccel^[j] u = 5 ∧
        ∃ t r k i, Seed t r k ∧ collatzAccel^[i] t = u := by
  let S := univ.filter (fun y : ResidueGroup q =>
    residueReduction (by omega : 8 ≤ q) y = Sched.r6275 ∧ 0.62 ≤ Initial.charge row5 q y)
  have hs : 3 ^ q ≤ 2 ^ 30 * S.card := initial.many hq.ge
  obtain ⟨U, j, hU, hw⟩ := FourRoute.Wide.from_one hq S hs
  refine ⟨U, j, hU, ?_⟩
  intro u hu
  obtain ⟨h5, t, r, E, ht, hr, he, hlo, htop, ⟨ho, hm⟩, hb⟩ := hw u hu
  have h1 : 0.62 + 0.18 * massAt t 0 ≤ massAt t 1 :=
    uncharge hq initial t (mem_filter.mp hm).2.2
  obtain ⟨h2, h3⟩ := entry_handoff (M := massAt t) (massAt_nonneg t 0) h1
    (early_comparison ho.pos)
  refine ⟨h5, t, r, r + E, _, ⟨ho, hlo, htop, hr, ?_, ht.ordinary, ht.accel odd_one ho,
    h2, h3⟩, hb ho⟩
  push_cast
  linarith only [(clock_trace_heights ht he).1]

theorem count_large {N : ℕ} (hN : 2 ^ (1387283184 : ℕ) ≤ N) :
    N ≤ 2 ^ (862127422 : ℕ) * (clockBand N).card := by
  obtain ⟨U, j, hU, hw⟩ := seed_of_precision (q := 99652) rfl
  refine Family.save (P := 863897756) (j := j) (fun u hu => (hw u hu).1) hU ?_ (by decide)
  intro u hu
  obtain ⟨t, r, k, i, hseed, hmeet⟩ := (hw u hu).2
  have hratio := big (d := 523385442) hseed.top hN (by decide)
  exact final_count hseed.odd.pos hseed.top (by decide) (count_column hseed hmeet hratio)

theorem count (N : ℕ) (hN : 2 ^ 9 ≤ N) :
    N ≤ 2 ^ (862127422 : ℕ) * (clockBand N).card :=
  Fine.merge hN (A := 1387283184) (by decide) count_large

/-- The unrounded bound, valid for every N. -/
theorem unrounded (N : ℕ) :
    ⌊(1 / 2 ^ (862127422 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  floor_general (by decide) (count N)

private theorem relax {n a b m : ℕ} (h : a ≤ b) (hm : n ≤ 2 ^ a * m) :
    n ≤ 2 ^ b * m :=
  hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))

/-- With the denominator written as 2^(2^e), one may take e = 30. -/
theorem density (N : ℕ) :
    ⌊(1 / 2 ^ (1073741824 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  floor_general (by decide) fun hN =>
    relax (a := 862127422) (by decide) (count N hN)

end CollatzLocal.Gate.Fine
end
