module

public import Level.Count.Forecast.BudgetState
import Level.Count.Lift.LiftAdvance

/-!
# Initial, terminal, and padded failure laws

The positive support of a law suffices at the terminal end. At the
other end we begin with the uniform law of an entire nonempty digit.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset FourRoute Real
open FourRoute.Sweep (scaled scaled_nonneg sum_scaled scaleEquiv)

variable {G : Finset ℕ} {R C i e n x d : ℕ}

private noncomputable def fiber (G : Finset ℕ) (R C i : ℕ) :
    Finset (Block.Coord (2400 + R)) := by
  classical
  exact univ.filter fun v => ¬ Routed G 2400 R C (i + 3 * v.val)

private theorem card_fiber (G : Finset ℕ) (R C i : ℕ) :
    (fiber G R C i).card = bad G 2400 R C i := by
  classical
  refine card_bij (fun v _ => v.val) ?_ ?_ ?_
  · intro v hv
    exact mem_filter.mpr ⟨mem_range.mpr v.val_lt, (mem_filter.mp hv).2⟩
  · intro v _ w _ h
    exact ZMod.val_injective _ h
  · intro v hv
    obtain ⟨hl, hm⟩ := mem_filter.mp hv
    have hval := ZMod.val_natCast_of_lt (mem_range.mp hl)
    refine ⟨(v : Block.Coord (2400 + R)), mem_filter.mpr ⟨mem_univ _, ?_⟩, hval⟩
    rwa [hval]

section
variable {α : Type*} [Fintype α] [DecidableEq α] {A : Finset α} {p : α → ℝ}

private noncomputable def flat (A : Finset α) (x : α) : ℝ :=
  if x ∈ A then (A.card : ℝ)⁻¹ else 0

omit [Fintype α] in
private theorem flat_nonneg (A : Finset α) (x : α) : 0 ≤ flat A x := by
  unfold flat
  split <;> positivity

omit [Fintype α] in
private theorem flat_positive (hA : A.Nonempty) (x : α) : 0 < flat A x ↔ x ∈ A := by
  have := hA.card_pos
  by_cases hx : x ∈ A
  · rw [flat, ite_eq_left hx]
    exact iff_of_true (by positivity) hx
  · simp [flat, hx]

private theorem sum_flat (hA : A.Nonempty) : ∑ x, flat A x = 1 := by
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp only [flat, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, mul_inv_cancel₀ hc]

private theorem flat_cross (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (ha : ∀ x, 0 < p x → x ∈ A) :
    ∑ x, -p x * log (flat A x) = log A.card := by
  calc
    _ = ∑ x, -p x * log (A.card : ℝ)⁻¹ := by
      refine sum_congr rfl fun x _ => ?_
      rcases (hp x).eq_or_lt with h | h
      · simp [← h]
      simp only [flat, ha x h, ite_true]
    _ = _ := by rw [← sum_mul, sum_neg_distrib, hs, log_inv]; ring

private theorem flat_entropy (hA : A.Nonempty) : ent (flat A) = log A.card := by
  simpa only [ent, negMulLog_def] using flat_cross (flat_nonneg A) (sum_flat hA)
    (fun x => (flat_positive hA x).mp)

omit [DecidableEq α] in
private theorem support_entropy (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (ha : ∀ x, 0 < p x → x ∈ A) :
    A.Nonempty ∧ ent p ≤ log A.card := by
  classical
  have hne : A.Nonempty := by
    by_contra h
    have hzero : ∑ x, p x ≤ 0 := sum_nonpos fun x _ => le_of_not_gt fun hx => h ⟨x, ha _ hx⟩
    exact one_pos.not_ge (hs.symm.le.trans hzero)
  exact ⟨hne, (ent_le_cross hp hs (flat_nonneg A) (sum_flat hne).le
    (fun x hx => (flat_positive hne x).mpr (ha x hx))).trans_eq (flat_cross hp hs ha)⟩

end

theorem initial (hi : i = 1 ∨ i = 2) (hbad : 0 < bad G 2400 R C i) :
    ∃ p, State G (2400 + R) C p ∧ loss p = scaledLoss (2400 + R) (bad G 2400 R C i) := by
  classical
  have hA : (fiber G R C i).Nonempty := card_pos.mp (by rwa [card_fiber])
  refine ⟨flat (fiber G R C i), ⟨flat_nonneg _, sum_flat hA, i, hi, ?_⟩, ?_⟩
  · intro x hx
    rw [show 2400 + R - 2400 = R by omega]
    exact (mem_filter.mp ((flat_positive hA x).mp hx)).2
  rw [loss, flat_entropy hA, card_fiber, scaledLoss]

theorem terminal {p : Block.Coord (2400 + R) → ℝ} (hs : State G (2400 + R) e p)
    (he : C ≤ e) (hx : Deficit G 2400 R C x) : (x : ℝ) ≤ loss p := by
  classical
  obtain ⟨j, hj, hmiss⟩ := hs.miss
  rw [show 2400 + R - 2400 = R by omega] at hmiss
  obtain ⟨hne,hent⟩ := support_entropy (A := fiber G R e j) hs.nn hs.sum
    (fun z hz => mem_filter.mpr ⟨mem_univ _, hmiss z hz⟩)
  rw [card_fiber] at hent
  have hb := hne.card_pos
  rw [card_fiber] at hb
  have hd := (scaledLoss_iff (n := 2400 + R) hb).mpr ((hx.mono (by decide) he le_rfl) j hj)
  refine hd.trans ?_
  unfold loss scaledLoss
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hent _) (by norm_num))
    (log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem pad {p : Block.Coord n → ℝ} (hn : 2400 ≤ n) (he : d ≤ e) (hs : State G n e p) :
    ∃ w : Block.Coord n, State G n (e - d) (fun x => scaled n d p (x - w)) := by
  obtain ⟨j, hj, hm⟩ := hs.miss
  let a := 2 ^ d * j / 3
  let w : Block.Coord n := a
  have hu : ¬3 ∣ 2 ^ d * j := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  refine ⟨w, ⟨fun x => scaled_nonneg (n := n) d hs.nn (x - w), ?_, 2 ^ d * j % 3, by omega, ?_⟩⟩
  · exact (Equiv.sum_comp (Equiv.subRight w) (scaled n d p)).trans ((sum_scaled n d p).trans hs.sum)
  intro x hx hroute
  let y : Block.Coord n := (scaleEquiv n d).symm (x - w)
  have hxy : 2 ^ d * y = x - w := (scaleEquiv n d).apply_symm_apply _
  have hc : x.val ≡ a + 2 ^ d * y.val [MOD 3 ^ (n - 1)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hxy]
    change x = w + (x - w)
    abel
  have hmod : 2 ^ d * j % 3 + 3 * x.val ≡
      2 ^ d * (j + 3 * y.val) [MOD 3 ^ (2400 + (n - 2400))] := by
    have hid : 2 ^ d * (j + 3 * y.val) = 2 ^ d * j % 3 + 3 * (a + 2 ^ d * y.val) := by
      have ht : 2 ^ d * j = 2 ^ d * j % 3 + 3 * a := (Nat.mod_add_div _ _).symm
      rw [mul_add, mul_left_comm (2 ^ d) 3, mul_add 3 a, ← add_assoc, ← ht]
    rw [hid, show 2400 + (n - 2400) = n - 1 + 1 by omega, pow_succ']
    exact (hc.mul_left' 3).add_left _
  have ht := (hroute.congr hmod).doubles
  rw [Nat.sub_add_cancel he] at ht
  exact hm y hx ht

end CollatzLocal.Narrow.Sweep
end
