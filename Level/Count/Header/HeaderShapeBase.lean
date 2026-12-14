module

public import Level.Count.Header.HeaderGroups
public import Level.Count.Lift.LiftShape
public import Level.Count.Selection.ProfileRule

/-!
# Choosing upper capacities and combining their costs

An empty second group encodes a single-capacity policy. For 26 marks
the comparison uses whichever sum of the two radii is larger, fixed
before the marks are placed.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay
open Gauss Finset

namespace UpperRows

def Admits (p : Profile) (a : ℕ) : Prop :=
  if p.wide = 0 then a = 4 else a = 7 ∨ a = 6

def Move (n r a d z : ℕ) : Prop :=
  ∃ f : Fin n → ℕ, (∀ i, f i ≤ a) ∧ Block.Payload r d f z

/-- The only input concerning binary expansion. Each pair of moves
uses one common relation, including when one group has no rows. -/
def PairExpansion : Prop :=
  ∀ (n m a b r d : ℕ) (u : ℤ) (v : ℝ),
    n ≤ 18 → m ≤ 18 → a ≤ 18 → b ≤ 18 → a ≤ r → b ≤ r → u % 2 = 1 →
    0 ≤ v → 1000 * v * sigma d ≤ ((radius n a + radius m b : ℕ) : ℝ) →
    ∃ R : ℕ → ℕ → Prop, Expands (shift v) (range (2 ^ d)) R ∧
      ∀ s t, R s t → ∃ z w, Move n r a d z ∧ Move m r b d w ∧
        (s : ℤ) + u * (↑(z + w) : ℤ) ≡ t [ZMOD 2 ^ d]

variable {p : Profile} {j a : ℕ}

private theorem Admits.bounds (h : Admits p a) : a ≤ 18 ∧ a ≤ p.steps := by
  unfold Admits at h
  unfold Profile.steps
  split at h <;> omega

private theorem allocate (hj : highCount p j ≤ highMax p) :
    ∃ n m a b : ℕ, n + m = highCount p j ∧ n ≤ 18 ∧ m ≤ 18 ∧
      Admits p a ∧ Admits p b ∧ upperRadius p j = radius n a + radius m b ∧
      n * highBound a + m * highBound b ≤ highAllowance p := by
  let N := highCount p j
  by_cases h : p.wide = 0
  · rw [highMax, ite_eq_left h] at hj
    refine ⟨N, 0, 4, 4, rfl, hj.trans (by decide), by decide,
      by simp [Admits, h], by simp [Admits, h], ?_, ?_⟩
    · simp [upperRadius, h, N]
    · simp [highBound, highAllowance, h, N] <;> omega
  rw [highMax, ite_eq_right h] at hj
  rcases le_total (radius (min N 2) 7 + radius (N - 2) 6) (radius N 6) with hl | hl
  · refine ⟨N, 0, 6, 6, rfl, hj.trans (by decide), by decide,
      by simp [Admits, h], by simp [Admits, h], ?_, ?_⟩
    · unfold N at hl
      simp [upperRadius, N, h, max_eq_left hl]
    · simp [highBound, highAllowance, h, N] <;> omega
  refine ⟨min N 2, N - 2, 7, 6, by unfold N; omega, by omega, by unfold N; omega,
    by simp [Admits, h], by simp [Admits, h], ?_, ?_⟩
  · unfold N at hl
    simp [upperRadius, N, h, max_eq_right hl]
  · simp [highBound, highAllowance, h, N] <;> omega

theorem assemble (hpair : PairExpansion) (hr : Regular p) (x y e j : ℕ) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (hj : highCount p j ≤ highMax p) {u : ℤ} (hu : u % 2 = 1) :
    ∃ A, HighShape p x y (p.width + e) j u A := by
  obtain ⟨n, m, a, b, ht, hn, hm, ha, hb, hd, hc⟩ := allocate hj
  obtain ⟨A, hA, rA, fillA⟩ := highGroups hr x y e a hx he ha
  obtain ⟨B, hB, rB, fillB⟩ := highGroups hr x y e b hx he hb
  refine ⟨n * A + m * B, ⟨dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _),
    ?_, ?_⟩⟩
  · simpa only [← ht, add_mul, mul_add, add_assoc, add_left_comm, add_comm] using
      (rA.mul_left n).add (rB.mul_left m)
  intro v hv hv' slots hlength
  rw [hd] at hv'
  obtain ⟨R, hR, hmove⟩ := hpair n m a b p.steps (highWidth p) u v hn hm
    ha.bounds.1 hb.bounds.1 ha.bounds.2 hb.bounds.2 hu hv hv'
  refine ⟨R, hR, ?_⟩
  intro s _ t _ hst
  obtain ⟨z, w, ⟨f,hf,hf'⟩, ⟨g,hg,hg'⟩, hzw⟩ := hmove s t hst
  have hleft : (slots.take n).length = n := by rw [List.length_take]; omega
  have hright : (slots.drop n).length = m := by rw [List.length_drop]; omega
  obtain ⟨U, hU, eU, loU, hiU⟩ := fillA (slots.take n) f z hleft hf hf'
  obtain ⟨V, hV, eV, loV, hiV⟩ := fillB (slots.drop n) g w hright hg hg'
  refine ⟨U + V, z + w, ?_, ?_, hzw, ?_, ?_⟩
  · simpa only [List.take_append_drop] using hU.append hV
  · rw [mul_add]
    exact eU.add eV
  · rw [← ht, add_mul]
    unfold period
    omega
  · have hsum : n * (period p * highBound a) + m * (period p * highBound b) ≤
        period p * highAllowance p := by
      rw [mul_left_comm n, mul_left_comm m, ← mul_add]
      exact Nat.mul_le_mul_left _ hc
    unfold period at hsum ⊢
    omega

end UpperRows
end CollatzLocal.Narrow.LiftReplay
end
