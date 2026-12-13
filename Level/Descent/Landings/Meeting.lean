module

public import Level.Descent.Base.Ceiling
import all Level.Descent.Base.PassageEscape
import CollatzPosDens.Maps.CollatzOfInverse
import Mathlib.Order.Preorder.Finite

/-!
# Joining a prescribed orbit before crossing a fixed ceiling

If an orbit stays above a level, the meeting point can be fixed before
choosing the sample size. The lower count holds in every sufficiently
large interval (N/3,N), with a bound on the time to reach that point.
-/

@[expose] public section
namespace CollatzLocal.Ceiling
open CollatzPosDens CollatzPosDens.Level.FixedTime Passage Gate Finset

variable {x y b M N : ℕ}

/-- The largest possible next odd state from an odd input. -/
def rim (x : ℕ) : ℕ := (3 * x + 1) / 2

theorem odd_next (hx : Odd x) : collatzAccel x ≤ rim x := by
  have h := two_pow_mul_collatzAccel x
  generalize padicValNat 2 (3 * x + 1) = k at h
  have hk : 2 ≤ 2 ^ k := by
    cases k with
    | zero =>
      rw [pow_zero, one_mul] at h
      have ho := odd_collatzAccel x
      rw [Nat.odd_iff] at hx ho
      omega
    | succ k =>
      rw [pow_succ]
      have := Nat.two_pow_pos k
      omega
  have := Nat.mul_le_mul_right (collatzAccel x) hk
  unfold rim
  omega

/-- Retain the index of the least odd state after the first odd update. -/
theorem marked_minimum (hx : Odd x) :
    ∃ i : ℕ, collatzAccel^[i + 1] x ≤ rim x ∧ Bottom (collatzAccel^[i + 1] x) := by
  classical
  have h : ∃ c : ℕ, ∃ i : ℕ, collatzAccel^[i + 1] x = c := ⟨collatzAccel x, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec h
  refine ⟨i, ?_, odd_iterate hx _, ?_, ?_⟩
  · rw [hi]
    exact le_trans (Nat.find_min' h ⟨0, rfl⟩) (odd_next hx)
  · rw [Function.iterate_succ_apply']
    exact unit_step _
  · intro j
    rw [← Function.iterate_add_apply, hi]
    exact Nat.find_min' h ⟨j + i, by rw [Nat.add_assoc]⟩

theorem orbit_point (hx : 0 < x) :
    ∃ b, b ≤ rim x ∧ Bottom b ∧ ∃ t : ℕ, collatz^[t] x = b := by
  obtain ⟨k, y, hy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨i, hi, hb⟩ := marked_minimum hy
  obtain ⟨t, _, ht⟩ := lift_time hy (i + 1)
  refine ⟨_, hi.trans ?_, hb, t + k, ?_⟩
  · have : y ≤ 2 ^ k * y := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
    unfold rim
    omega
  · rw [Function.iterate_add_apply, collatz_iterate_two_pow_mul, ht]

open Classical in
/-- Starts that meet b quickly and never go below b, even after the meeting. -/
noncomputable def arrivals (b N : ℕ) : Finset ℕ :=
  {y ∈ range N | N < 3 * y ∧ Odd y ∧ (∀ i : ℕ, b ≤ collatz^[i] y) ∧
    ReachWithin collatz b y ⌊(10.42818 : ℝ) * Real.log ((y : ℝ) / b)⌋₊ ∧
    ReachWithin collatzAccel b y ⌊(3.47606 : ℝ) * Real.log ((y : ℝ) / b)⌋₊}

theorem arrival_count (hb : Bottom b) (hn : 2 ^ (4269617743 : ℕ) * b ≤ N) :
    N ≤ 2 ^ (3746232315 : ℕ) * b * (arrivals b N).card := by
  classical
  obtain ⟨A, ha, hA⟩ := first_entry hb.1 hb.2.1 le_rfl hn
  have sub : A ⊆ arrivals b N := by
    intro y hy
    obtain ⟨hl, hu, ho, he⟩ := ha y hy
    have hs := stays ho (minimum_of_entry hb he) le_rfl
    obtain ⟨i, hi, _, ht⟩ := he.1
    exact mem_filter.mpr ⟨mem_range.mpr hu, hl, ho, fun j =>
      le_of_not_gt (fun h => hs ⟨j,h⟩), he.2, i, Nat.le_floor ht, hi⟩
  have hc : N ≤ 2 ^ (3746232315 : ℕ) * b * A.card := by exact_mod_cast hA
  exact hc.trans (Nat.mul_le_mul_left _ (card_le_card sub))

/-- The meeting point depends on the original orbit but not on N. -/
theorem common_point (hx : 0 < x) (hs : ∀ j : ℕ, M ≤ collatz^[j] x) :
    ∃ b, M ≤ b ∧ b ≤ rim x ∧ (∃ j : ℕ, collatz^[j] x = b) ∧
      ∀ N, 2 ^ (4269617743 : ℕ) * b ≤ N →
        N ≤ 2 ^ (3746232315 : ℕ) * b * (arrivals b N).card := by
  obtain ⟨b, hu, hb, j, hj⟩ := orbit_point hx
  exact ⟨b, (hs j).trans_eq hj, hu, ⟨j,hj⟩, fun _ hn => arrival_count hb hn⟩

/-- A nonrepeating odd orbit has a future minimum in (M,(3M+1)/2]. -/
theorem thin_minimum (hx : Odd x)
    (hd : ∀ i j : ℕ, collatzAccel^[i] x = collatzAccel^[j] x → i = j) (hm : x ≤ M) :
    ∃ b, M < b ∧ b ≤ rim M ∧ Bottom b ∧ ∃ j : ℕ, collatzAccel^[j] x = b := by
  let f : ℕ → ℕ := fun i => collatzAccel^[i] x
  have hinj : Function.Injective f := fun {i j} => hd i j
  have hfin : (f ⁻¹' Set.Iic M).Finite := (Set.finite_Iic M).preimage hinj.injOn
  obtain ⟨j, hj, hlast⟩ := hfin.exists_maximal ⟨0, hm⟩
  change collatzAccel^[j] x ≤ M at hj
  obtain ⟨i, hle, hb⟩ := marked_minimum (odd_iterate hx j)
  refine ⟨_, ?_, hle.trans ?_, hb, i + 1 + j, Function.iterate_add_apply ..⟩
  · rw [← Function.iterate_add_apply]
    apply lt_of_not_ge
    intro h
    have : i + 1 + j ≤ j := hlast h (by omega)
    omega
  · unfold rim
    omega

open Classical in
/-- The count only asks where the path bottoms out, with no upper
restriction on other values along that path. -/
noncomputable def bandHits (M N : ℕ) : Finset ℕ :=
  {y ∈ range N | N < 3 * y ∧ Odd y ∧
    ∃ b : ℕ, M < b ∧ b ≤ rim M ∧ (∃ i : ℕ, collatz^[i] y = b) ∧
      ∀ j : ℕ, b ≤ collatz^[j] y}

theorem required_band (hx : Odd x)
    (hd : ∀ i j : ℕ, collatzAccel^[i] x = collatzAccel^[j] x → i = j) (hm : x ≤ M)
    (hn : 2 ^ (4269617743 : ℕ) * rim M ≤ N) :
    N ≤ 2 ^ (3746232315 : ℕ) * rim M * (bandHits M N).card := by
  classical
  obtain ⟨b, hl, hu, hb, _⟩ := thin_minimum hx hd hm
  have hc := arrival_count hb ((Nat.mul_le_mul_left _ hu).trans hn)
  apply hc.trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hu)
  apply card_le_card
  intro y hy
  obtain ⟨hy', ha, ho, hmin, ⟨i, _, hit⟩, _⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy', ha, ho, b, hl, hu, ⟨i, hit⟩, hmin⟩

/-- Arbitrarily high bands with too few minima force repetition for
every positive start, including starts outside the tested intervals. -/
theorem repeats_of_thin_bands
    (ht : ∀ K : ℕ, ∃ M N : ℕ, K ≤ M ∧ 2 ^ (4269617743 : ℕ) * rim M ≤ N ∧
      2 ^ (3746232315 : ℕ) * rim M * (bandHits M N).card < N) :
    ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ collatz^[i] x = collatz^[j] x := by
  apply ordinary_repeat_of_accel
  intro x hx
  obtain ⟨M, N, hM, hN, hthin⟩ := ht x
  by_contra! h
  apply hthin.not_ge
  apply required_band hx _ hM hN
  intro i j he
  exact le_antisymm (not_lt.mp fun hji => h j i hji he.symm)
    (not_lt.mp fun hij => h i j hij he)

end CollatzLocal.Ceiling
end
