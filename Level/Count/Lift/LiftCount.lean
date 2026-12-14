module

public import Level.Count.Lift.Lift

/-!
# Lifting successful routes to finer ternary precision

In a successful source class one fixed word suffices. Among all its lifts the
high digit block of the receiver is an affine permutation. Counting failures
separately over each source class avoids any independence assumption.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime

variable {G F : Finset ℕ} {q R C i x y s d : ℕ}

/-- An arbitrary carry from the coarse congruence can be absorbed in the new
high block. Adding a multiple of the full modulus lets us work in naturals. -/
theorem carry_exists {a b m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : a ≡ b [MOD m]) :
    ∃ t, a + m * t ≡ b [MOD m * n] := by
  have hle : a ≤ m * n * a + b :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hn)).trans (Nat.le_add_right _ _)
  have h0 : m * n * a + b ≡ b [MOD m * n] := Nat.ModEq.modulus_mul_add
  have h1 := h.trans (h0.of_dvd (dvd_mul_right m n)).symm
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hle).mp h1
  exact ⟨t, ht ▸ h0⟩

/-- The high blocks form a permutation because the linear coefficient is a
power of two. Injectivity on the finite range is the direction used below. -/
theorem high_injective (C s t : ℕ) :
    Set.InjOn (fun v => (t + 2 ^ C * v) % 3 ^ s) ↑(range (3 ^ s)) := by
  intro a ha b hb e
  have hc : 2 ^ C * a ≡ 2 ^ C * b [MOD 3 ^ s] := Nat.ModEq.add_left_cancel' t e
  have h := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left s).pow_right C) hc
  exact h.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)

/-- The same numerator applies to every lift. The constant `t` absorbs the
carry from the chosen representative of the old receiver class. -/
theorem lift_congruence {H : ℕ} (s : ℕ)
    (h : H + 3 ^ R * y ≡ 2 ^ C * x [MOD 3 ^ (q + R)]) :
    ∃ t, ∀ v : ℕ,
      H + 3 ^ R * (y + 3 ^ q * ((t + 2 ^ C * v) % 3 ^ s)) ≡
        2 ^ C * (x + 3 ^ (q + R) * v) [MOD 3 ^ (q + s + R)] := by
  obtain ⟨t, ht⟩ := carry_exists (by positivity) (by positivity : 0 < 3 ^ s) h
  refine ⟨t, fun v => ?_⟩
  rw [show q + s + R = q + R + s by omega, pow_add (3 : ℕ) (q + R) s]
  have hm := ((Nat.mod_modEq (t + 2 ^ C * v) (3 ^ s)).mul_left'
    (3 ^ (q + R))).add_left (H + 3 ^ R * y)
  calc
    _ = H + 3 ^ R * y + 3 ^ (q + R) * ((t + 2 ^ C * v) % 3 ^ s) := by
      rw [pow_add]; ring
    _ ≡ H + 3 ^ R * y + 3 ^ (q + R) * (t + 2 ^ C * v) [MOD 3 ^ (q + R) * 3 ^ s] := hm
    _ = H + 3 ^ R * y + 3 ^ (q + R) * t + 3 ^ (q + R) * (2 ^ C * v) := by ring
    _ ≡ 2 ^ C * x + 3 ^ (q + R) * (2 ^ C * v) [MOD 3 ^ (q + R) * 3 ^ s] :=
      ht.add_right _
    _ = _ := by ring

theorem lift_lt {m n a b : ℕ} (ha : a < m) (hb : b < n) :
    a + m * b < m * n := by
  have h := Nat.mul_le_mul_left m hb
  rw [Nat.mul_succ] at h
  omega

open Classical in
theorem Routed.bad_extensions (h : Routed G q R C x) (loss : LiftLoss G F q s d) :
    d * #{v ∈ range (3 ^ s) | ¬ Routed F (q+s) R C (x + 3 ^ (q+R) * v)} ≤ 3 ^ s := by
  obtain ⟨w, hw, hr, a, ha, hb, hc⟩ := h
  obtain ⟨t, ht⟩ := lift_congruence s hc
  refine le_trans (Nat.mul_le_mul_left d ?_) (loss _ ha)
  apply card_le_card_of_injOn fun v => (t + 2 ^ C * v) % 3 ^ s
  · intro v hv
    have hlim := Nat.mod_lt (t + 2 ^ C * v) (by positivity : 0 < 3 ^ s)
    refine mem_filter.mpr ⟨mem_range.mpr hlim, fun hmem => (mem_filter.mp hv).2 ?_⟩
    exact ⟨w, hw, hr, _, hmem, by rw [pow_add]; exact lift_lt hb hlim, ht v⟩
  · intro a ha b hb e
    exact high_injective C s t (mem_filter.mp ha).1 (mem_filter.mp hb).1 e

open Classical in
private theorem split_count (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m) (n : ℕ) :
    #{k ∈ range (m*n) | P k} ≤
      ∑ a ∈ range m, #{b ∈ range n | P (a + m*b)} := by
  let A := (range m ×ˢ range n).filter fun p => P (p.1 + m*p.2)
  have he : A.card = ∑ a ∈ range m, #{b ∈ range n | P (a + m*b)} := by
    simp only [A, card_eq_sum_ones, sum_filter, sum_product]
  rw [← he]
  apply card_le_card_of_injOn fun k => (k % m, k / m)
  · intro k hk
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hk
    have hlt : k / m < n := (Nat.div_lt_iff_lt_mul hm).mpr
      ((mem_range.mp h₁).trans_eq (mul_comm _ _))
    refine mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt k hm), mem_range.mpr hlt⟩, ?_⟩
    simpa only [Nat.mod_add_div] using h₂
  · intro a _ b _ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact (Nat.mod_add_div a m).symm.trans (by rw [e₁, e₂]; exact Nat.mod_add_div b _)

/-- Integer form of the transfer `b ↦ b + (1-b)/d`, computed separately for
each digit and for arbitrary fixed odd and halving costs. -/
theorem bad_lift (hq : 0 < q) (hd : 0 < d) (loss : LiftLoss G F q s d) (R C i : ℕ) :
    d * bad F (q + s) R C i ≤ ((d - 1) * bad G q R C i + 3 ^ (q + R - 1)) * 3 ^ s := by
  classical
  let m := 3 ^ (q + R - 1)
  let n := 3 ^ s
  let P (X : ℕ) := ¬ Routed F (q + s) R C (i + 3 * X)
  let B (X : ℕ) := ¬ Routed G q R C (i + 3 * X)
  have hpow : 3 ^ (q + R) = 3 * m := by
    unfold m
    conv_lhs => rw [show q + R = (q + R - 1) + 1 by omega, pow_succ']
  have htop : 3 ^ (q + s + R - 1) = m * n := by
    rw [show q + s + R - 1 = q + R - 1 + s by omega, pow_add]
  have hfib (X : ℕ) (_ : X ∈ range m) :
      d * #{v ∈ range n | P (X + m * v)} ≤
      ((d - 1) * (if B X then 1 else 0) + 1) * n := by
    by_cases hB : B X
    · rw [ite_eq_left hB, mul_one, Nat.sub_add_cancel hd]
      exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans_eq (card_range _))
    rw [ite_eq_right hB, mul_zero, zero_add, one_mul]
    have hroute : Routed G q R C (i + 3 * X) := not_not.mp hB
    have h := hroute.bad_extensions loss
    rw [hpow] at h
    simpa only [P, n, mul_add, ← add_assoc, ← mul_assoc] using h
  have hs := sum_le_sum hfib
  rw [← mul_sum, ← sum_mul, sum_add_distrib, ← mul_sum, ← sum_filter, ← card_eq_sum_ones,
    sum_const, smul_eq_mul, mul_one, card_range] at hs
  have hsub := split_count P (show 0 < m by unfold m; positivity) n
  have he : bad F (q + s) R C i = #{k ∈ range (m*n) | P k} := by
    unfold bad
    rw [htop]
  rw [he]
  refine (Nat.mul_le_mul_left d hsub).trans ?_
  simpa only [B, bad, m, n] using hs

end CollatzLocal.Narrow
end
