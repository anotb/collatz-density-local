module

public import Level.Five.BlockTrace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine errors and weighted layers of inverse traces

A suffix of slope 2^f / 3^r transports the affine error from an earlier
letter. At a running minimum of the slope no such suffix expands it.
The estimates below count distinct endpoints, with no choice of path
or uniqueness assumption across layers.
-/

@[expose] public section
namespace FourRoute.Trace

variable {u x j E : ℕ}

/-- Bound the slope of every suffix at a split of the given clocks,
with a common integer scale to allow division-free induction.
For m = 1 and B = 3^j, cancellation of 3^i gives 2^f ≤ 3^r. -/
def SuffixBound (u x j E m B : ℕ) : Prop :=
  ∀ y i k r f, Trace u y i k → Trace y x r f → i + r = j → k + f = E →
    m * 3^i * 2^f ≤ B

/-- Each inverse letter costs at most half a unit before transport.
Pure doublings add no affine error. -/
theorem affine_error (p : Trace u x j E) {m B : ℕ} (h : SuffixBound u x j E m B) :
    2 * (m * 2^E * u) ≤ 2 * (m * 3^j * x) + j * B := by
  induction p generalizing m with
  | refl => simp
  | @doubles v j E p d ih =>
    have bound : SuffixBound u v j E (m * 2^d) B := by
      intro y i k r f a b hj he
      have l := h y i k r (f+d) a (b.doubles d) hj (by omega)
      rw [pow_add] at l
      convert l using 1
      ring
    rw [pow_add]
    convert ih bound using 1 <;> ring
  | @letter v j E d t p hd ht he ih =>
    have bound : SuffixBound u v j E (m * 2^d) B := by
      intro y i k r f a b hj hk
      have l := h y i k (r+1) (f+d) a (b.letter hd ht he) (by omega) (by omega)
      rw [pow_add] at l
      convert l using 1
      ring
    have cost : m * 3^j * 2 ≤ B := by
      have l := bound v j E 0 0 p (.refl p.pos) rfl rfl
      rw [pow_zero, mul_one, mul_right_comm] at l
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)).trans l
    rw [pow_add, pow_succ]
    calc
      _ = 2 * (m * 2^d * 2^E * u) := by ring
      _ ≤ _ := ih bound
      _ = 2 * (m * 3^j * (2^d * v)) + j * B := by ring
      _ = 2 * (m * (3^j * 3) * t) + j * B + m * 3^j * 2 := by
        rw [← he]
        ring
      _ ≤ _ := by
        rw [Nat.add_mul j 1, one_mul, ← add_assoc]
        exact Nat.add_le_add_left cost _

/-- The affine shift only decreases the ideal endpoint. -/
theorem affine_lower (p : Trace u x j E) : 3^j * x ≤ 2^E * u := by
  induction p with
  | refl => simp
  | @doubles v j E p d ih =>
    rw [pow_add, mul_left_comm, mul_comm (2^E), mul_assoc]
    exact Nat.mul_le_mul_left _ ih
  | @letter v j E d t p hd ht he ih =>
    rw [pow_succ, pow_add, mul_comm (2^E), mul_assoc, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.le.intro he)).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ ih)

/-- At a slope minimum, endpoints with equal clocks lie in an interval
of length at most j/2. Only the smaller endpoint needs the suffix bound. -/
theorem half_width {y : ℕ} (p : Trace u x j E) (s : Trace u y j E)
    (h : SuffixBound u y j E 1 (3^j)) : 2*x ≤ 2*y + j := by
  have l := s.affine_error h
  simp only [one_mul] at l
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℕ)^j)
  calc
    _ = 2 * (3^j * x) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 2 p.affine_lower).trans l
    _ = _ := by ring

open Finset

/-- For odd endpoints in digit two, the spacing is six.
Combined with the half-width this allows at most one point per twelve
units of odd depth, plus one endpoint. -/
theorem layer_card {A : Finset ℕ}
    (h : ∀ x ∈ A, Trace u x j E ∧ SuffixBound u x j E 1 (3^j) ∧ Odd x ∧ x % 3 = 2) :
    A.card ≤ j/12 + 1 := by
  let f := fun x : ℕ => x/6 % (j/12 + 1)
  have hm : Set.MapsTo f (A : Set ℕ) (↑(range (j/12 + 1))) :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  have hi : Set.InjOn f (A : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨p, hp, ⟨a, ha⟩, dx⟩ := h x hx
    obtain ⟨s, hs, ⟨b, hb⟩, dy⟩ := h y hy
    have l := half_width p s hs
    have r := half_width s p hp
    have he : x/6 = y/6 := by
      refine Nat.ModEq.eq_of_abs_lt (m := j/12 + 1) eq ?_
      rw [abs_lt]
      omega
    omega
  simpa using card_le_card_of_injOn f hm hi

/-- Sum geometrically decaying weights over a finite collection of
synchronized layers. No infinite series or disjointness between depths
is needed. The Collatz entropy split uses q = 219/220 and b = 220. -/
theorem weighted_layers (A : ℕ → Finset ℕ) (E : ℕ → ℕ) (J D : ℕ)
    {q b : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ b) (he : b * (1 - q) = 1)
    (h : ∀ i < D, ∀ x ∈ A (J+i), Trace u x (J+i) (E (J+i)) ∧
      SuffixBound u x (J+i) (E (J+i)) 1 (3^(J+i)) ∧ Odd x ∧ x % 3 = 2) :
    ∑ i ∈ range D, ((A (J+i)).card : ℝ) * q^(J+i) ≤ b * (J+b+11) * q^J / 12 := by
  let T := fun j : ℕ => b * (j+b+11) * q^j / 12
  have step (j : ℕ) : T j - T (j+1) = (j+12:ℝ)*q^j / 12 := by
    unfold T
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linear_combination (((j:ℝ)+b+12)*q^j/12)*he
  refine le_trans (b := ∑ i ∈ range D, (T (J+i) - T (J+(i+1)))) (sum_le_sum ?_) ?_
  · intro i hi
    rw [← Nat.add_assoc, step, mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
    rw [le_div_iff₀ (by norm_num)]
    have hc := layer_card (h i (mem_range.mp hi))
    have hn : (A (J+i)).card * 12 ≤ J+i+12 := by omega
    exact_mod_cast hn
  · rw [sum_range_sub' (fun i => T (J+i)), Nat.add_zero]
    exact sub_le_self _ (by unfold T; positivity)

end FourRoute.Trace
end
