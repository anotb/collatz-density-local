module

public import Level.Five.LiftFiber
public import Level.Header.Shift
import all Level.Route.Fiber

/-!
# Slices of a ten-letter lift

Separate the low ten ternary digits in a coordinate. The least
successful slice gives a lower bound for the full success fiber.
The largest failure slice gives the reverse comparison.
-/

@[expose] public section

namespace FourRoute.Wide

open Finset Real
open scoped Pointwise
open Route (P loss fiber)

noncomputable def slice (n : ℕ) (p : ℤ → Prop) (z : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter fun u => p (z + Q * (u.val : ℤ))

lemma P_next {n : ℕ} (hn : 1 ≤ n) : P (n + 10) = 3 ^ 10 * P n := by
  unfold P
  rw [show n + 10 - 1 = 10 + (n - 1) by omega, pow_add]

theorem fiber_count {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) (y : ℤ) :
    (fiber (n + 10) p y).card =
      ∑ r ∈ range (3 ^ 10), (slice n p (y + 3 * (r : ℤ))).card := by
  classical
  unfold fiber slice
  rw [Route.count_representatives, P_next hn, Route.sum_digit_blocks]
  refine sum_congr rfl fun r _ => ?_
  rw [Route.count_representatives]
  refine sum_congr rfl fun k _ => ?_
  have h : y + 3 * ((↑(3 ^ 10 * k + r : ℕ)) : ℤ) =
      y + 3 * (r : ℤ) + Q * (k : ℤ) := by
    unfold Q
    push_cast
    ring
  rw [h]

lemma slice_at {n : ℕ} {r : ℤ → Prop} {z : ℤ} {u : ZMod (P n)} :
    u ∈ slice n r z ↔ r (z + Q * (u.val : ℤ)) := by
  classical
  simp [slice]

/-- Every difference of a source fiber element and an allowed shift is
the rescaled coordinate of a reachable slice element. -/
lemma forward_sum {n D : ℕ} {p r : ℤ → Prop} {z y : ℤ} (h : Link n D p r)
    (hz : ¬ (3 : ℤ) ∣ z) (hy : ¬ (3 : ℤ) ∣ y) :
    (fiber n p y + (-shifts n D z y)).card ≤ (slice n r z).card := by
  classical
  rw [← card_image_of_injective (slice n r z) (scale_bijective n D).1]
  apply card_le_card
  intro v hv
  obtain ⟨x, hx, s, hs, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨t, ht, rfl⟩ := Finset.mem_neg.mp hs
  obtain ⟨u, hu⟩ := (scale_bijective n D).2 (x + -t)
  change (2 : ZMod (P n)) ^ D * u = x + -t at hu
  refine mem_image.mpr ⟨u, ?_, hu⟩
  refine slice_at.mpr (h z y hz hy u t ht ?_)
  rw [hu, add_assoc, neg_add_cancel, add_zero]
  exact fiber_at.mp hx

/-- The same rescaling sends a missed slice into the complement of the
source fiber for every allowed shift. -/
lemma back_sum {n D : ℕ} {p r : ℤ → Prop} {z y : ℤ} (h : Link n D p r)
    (hz : ¬ (3 : ℤ) ∣ z) (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ A : Finset (ZMod (P n)), A.card = (slice n (fun x => ¬ r x) z).card ∧
      (A + shifts n D z y).card ≤ (fiber n (fun x => ¬ p x) y).card := by
  classical
  refine ⟨(slice n (fun x => ¬ r x) z).image ((2 : ZMod (P n)) ^ D * ·),
    card_image_of_injective _ (scale_bijective n D).1, card_le_card ?_⟩
  intro v hv
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
  refine fiber_at.mpr (fun hp => ?_)
  exact (slice_at.mp hu) (h z y hz hy u t ht hp)

private lemma unit_shift {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) (r : ℕ) :
    ¬ (3 : ℤ) ∣ y + 3 * (r : ℤ) :=
  fun h => hy ((dvd_add_left (dvd_mul_right (3 : ℤ) (r : ℤ))).mp h)

theorem small_slice {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ z : ℤ, ¬ (3 : ℤ) ∣ z ∧ (slice n p z).card * 3 ^ 10 ≤ (fiber (n + 10) p y).card := by
  let f (r : ℕ) := (slice n p (y + 3 * (r : ℤ))).card
  obtain ⟨r, _, hr⟩ := exists_min_image (range (3 ^ 10)) f ⟨0, mem_range.mpr (by positivity)⟩
  refine ⟨y + 3 * (r : ℤ), unit_shift hy r, ?_⟩
  rw [fiber_count hn, Nat.mul_comm]
  simpa only [card_range, smul_eq_mul] using card_nsmul_le_sum _ f (f r) hr

theorem large_slice {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ z : ℤ, ¬ (3 : ℤ) ∣ z ∧ (slice n p z).card * 3 ^ 10 ≥ (fiber (n + 10) p y).card := by
  let f (r : ℕ) := (slice n p (y + 3 * (r : ℤ))).card
  obtain ⟨r, _, hr⟩ := exists_max_image (range (3 ^ 10)) f ⟨0, mem_range.mpr (by positivity)⟩
  refine ⟨y + 3 * (r : ℤ), unit_shift hy r, ?_⟩
  rw [fiber_count hn, Nat.mul_comm]
  simpa only [card_range, smul_eq_mul] using sum_le_card_nsmul _ f (f r) hr

lemma loss_lift {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    loss (n + 10) (k * 3 ^ 10) = loss n k := by
  unfold loss
  rw [P_next hn, Nat.mul_comm k, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity)]

theorem can_link {q n : ℕ} (hq : q < n) (G : ℕ → Prop) (e D : ℕ) :
    Link n D (Can q G n e) (Can q G (n + 10) (e + D)) := by
  unfold Can
  rw [show n + 10 - q = 10 + (n - q) by omega, show e + D + 1 = D + (e + 1) by omega]
  intro z y _ _ x t ht p u hu hin
  obtain ⟨v, hv, hout⟩ := block_trace (by omega : 1 ≤ n) hu x t ht hin
  obtain ⟨w, hw, hG⟩ := p v hv.pos hout
  exact ⟨w, hv.trans hw, hG⟩

variable {q n e D : ℕ} {G : ℕ → Prop} {d d' : ℝ}

/-- It suffices to bound the loss of each potential failure slice whose
sumset lies in the failure fiber of digit one. -/
theorem back_step (h : BadReal q G n e d)
    (hne : ∀ z : ℤ, ¬ (3 : ℤ) ∣ z → (shifts n D z 1).Nonempty)
    (hinc : ∀ z : ℤ, ¬ (3 : ℤ) ∣ z → ∀ A : Finset (ZMod (P n)), A.Nonempty →
      d ≤ loss n (A + shifts n D z 1).card → d' ≤ loss n A.card) :
    BadReal q G (n + 10) (e + D) d' := by
  have hq := h.1
  have hn : 1 ≤ n := by omega
  have h1 : ¬ (3 : ℤ) ∣ 1 := by norm_num
  refine ⟨by omega, ?_⟩
  intro y hy hnew
  obtain ⟨z, hz, hlarge⟩ := large_slice hn (fun x => ¬ Can q G (n + 10) (e + D) x) hy
  obtain ⟨A, hcard, hback⟩ := back_sum (can_link hq G e D) hz h1
  rw [← hcard] at hlarge
  have ha : A.Nonempty := by
    apply card_pos.mp
    have hpos := hnew.card_pos.trans_le hlarge
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at hpos
    exact (lt_irrefl _) hpos
  have hp := (ha.add (hne z hz)).card_pos
  have hold := h.2 1 h1 (card_pos.mp (hp.trans_le hback))
  have hbound := hinc z hz A ha (hold.trans (loss_card n hp hback))
  have hnew' := loss_card (n + 10) hnew.card_pos hlarge
  rw [loss_lift hn] at hnew'
  exact hbound.trans hnew'

end FourRoute.Wide
end
