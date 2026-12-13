module

public import Level.Short.SproutSquareBranch
public import Level.Short.SproutSquareTable

/-!
# A square-root lower bound in each clock band

Use the four disjoint classes indexed by the predecessor of x. Inside
each class we can count both the direct child and, when permitted, a
second child via an inverse letter of exponent one. Their respective
costs are proportional to inverse square roots of their growth factors.
The certificate modulo 243 guarantees that one child receives at most
its share. The induction requires only integer arithmetic.
-/

@[expose] public section
namespace CollatzLocal.Sprout

open Finset CollatzLocal.Five

namespace Square

variable {x e y N : ℕ}

private theorem pay {C d q w a b : ℕ} (hd : 0 < d) (hy : 0 < weight y)
    (hs : d * y ≤ q * x) (hw : q * w ^ 2 ≤ d * 1000 ^ 2)
    (hc : N * (weight y) ^ 2 ≤ C * y * a ^ 2)
    (h : 1000 * weight x * a ≤ w * weight y * b) :
    N * (weight x) ^ 2 ≤ C * x * b ^ 2 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < d * 1000 ^ 2 * (weight y) ^ 2)
  calc
    _ = d * (N * (weight y) ^ 2) * (1000 * weight x) ^ 2 := by ring
    _ ≤ d * (C * y * a ^ 2) * (1000 * weight x) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    _ = C * (d * y) * (1000 * weight x * a) ^ 2 := by ring
    _ ≤ C * (q * x) * (w * weight y * b) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (Nat.pow_le_pow_left h 2)
    _ = q * w ^ 2 * ((weight y) ^ 2 * (C * x * b ^ 2)) := by ring
    _ ≤ d * 1000 ^ 2 * ((weight y) ^ 2 * (C * x * b ^ 2)) :=
      Nat.mul_le_mul_right _ hw
    _ = _ := by ring

private theorem share {a b c d t u v w z p : ℕ}
    (hc : a + b + c + d ≤ t) (hw : p ≤ u + v + w + z) :
    p * a ≤ u * t ∨ p * b ≤ v * t ∨ p * c ≤ w * t ∨ p * d ≤ z * t := by
  have hc' := Nat.mul_le_mul_left p hc
  have hw' := Nat.mul_le_mul_right t hw
  simp only [Nat.mul_add, Nat.add_mul] at hc' hw'
  omega

private theorem choose {p t : ℕ} (s : Letter x e y) (hx : Paced x)
    (h : p * (side N x y).card ≤ fee e y * t) :
    p * (branch N y).card ≤ single e * weight y * t ∨
    Extra e y ∧ p * (branch N (2 * y / 3)).card ≤ double e * weight (2 * y / 3) * t := by
  by_cases he : Extra e y
  · have hc := (Nat.mul_le_mul_left p (pair_count N s hx he)).trans h
    rw [fee, ite_eq_left he, Nat.add_mul, Nat.mul_add] at hc
    by_cases h₁ : p * (branch N y).card ≤ single e * weight y * t
    · exact .inl h₁
    exact .inr ⟨he, by omega⟩
  · rw [fee, ite_eq_right he, Nat.add_zero] at h
    exact .inl ((Nat.mul_le_mul_left p (direct_count N s hx)).trans h)

private theorem claim {C : ℕ} (s : Letter x e y) (hx : Paced x) (hy : ¬ 3 ∣ y)
    (he : e ≤ 13) (hN : 180000 * 9 * x < N)
    (ih : ∀ z : ℕ, x < z → Paced z → ¬ 3 ∣ z → 2 ^ 9 * z ≤ N →
      N * (weight z) ^ 2 ≤ C * z * (branch N z).card ^ 2)
    (h : 1000 * weight x * (side N x y).card ≤ fee e y * (branch N x).card) :
    N * (weight x) ^ 2 ≤ C * x * (branch N x).card ^ 2 := by
  have hq : 3 * y ≤ 2 ^ e * x := (Nat.le_succ _).trans_eq s.eqn
  have hu := hq.trans (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) he))
  obtain ⟨h₁, h₂⟩ := rate_bounds s.large he
  rcases choose s hx h with h | ⟨h', h⟩
  · exact pay (by decide) (weight_bounds hy).1 hq h₁
      (ih y (s.grows hx.1) (hx.advance s) hy (by omega)) h
  · have hs : 9 * (2 * y / 3) ≤ 2 ^ (e + 1) * x := by rw [← s.pair_eqn h']; omega
    exact pay (by decide) (weight_bounds h'.2.2).1 hs h₂
      (ih _ (s.pair_grows hx.1 h') (hx.pair s h') h'.2.2 (by omega)) h

private theorem stop {a b : ℕ} (hu : ¬ 3 ∣ x) (hc : a ≤ b)
    (hN : N ≤ 180000 * a ^ 2 * x) :
    N * (weight x) ^ 2 ≤ (180000 * 64 ^ 2) * x * b ^ 2 := by
  calc
    N * (weight x) ^ 2 ≤ 180000 * a ^ 2 * x * 64 ^ 2 :=
      Nat.mul_le_mul hN (Nat.pow_le_pow_left (weight_bounds hu).2 2)
    _ = 180000 * 64 ^ 2 * x * a ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)

private theorem side_pos (s : Letter x e y) (hx : Paced x) (hy : ¬ 3 ∣ y)
    {f : ℕ} (he : e ≤ f) (hN : 2 ^ 9 * (2 ^ f * x) ≤ 3 * N) :
    0 < (side N x y).card := by
  have h : 3 * y ≤ 2 ^ f * x := (Nat.le_succ _).trans (s.eqn.trans_le
    (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) he)))
  exact (paced_pos (hx.advance s) hy (by omega : 2 ^ 9 * y ≤ N)).trans_le (direct_count N s hx)

private theorem tree (N l : ℕ) :
    ∀ x : ℕ, N ≤ x + l → Paced x → ¬ 3 ∣ x → 2 ^ 9 * x ≤ N →
      N * (weight x) ^ 2 ≤ (180000 * 64 ^ 2) * x * (branch N x).card ^ 2 := by
  induction l with
  | zero =>
    intro x hl hx _ hN
    have := hx.1
    omega
  | succ l ih =>
    intro x hl hx hu hN
    by_cases h₁ : N ≤ 180000 * x
    · exact stop (a := 1) hu (paced_pos hx hu hN) (by simpa using h₁)
    obtain ⟨e, f, a, b, ha, hb, hef, hf, hua, hub, hsum⟩ := weighted_fork hu
    have h2 := ha.large
    have hcard := side_count N hx ha hb ha.shift hb.shift hef (by omega) (by omega)
    have hpa := side_pos (N := N) ha hx hua (hef.le.trans hf) (by omega)
    have hpb := side_pos (N := N) hb hx hub hf (by omega)
    by_cases h₂ : N ≤ 180000 * 4 * x
    · exact stop (a := 2) hu (by omega) h₂
    have hpc := side_pos (N := N) ha.shift hx (by omega) (show e + 6 ≤ 12 by omega) (by omega)
    by_cases h₃ : N ≤ 180000 * 9 * x
    · exact stop (a := 3) hu (by omega) h₃
    have child := fun z (hz : x < z) => ih z (by omega)
    rcases share hcard hsum with h | h | h | h
    · exact claim ha hx hua (by omega) (by omega) child h
    · exact claim hb hx hub (by omega) (by omega) child h
    · exact claim ha.shift hx (by omega) (by omega) (by omega) child h
    · exact claim hb.shift hx (by omega) (by omega) (by omega) child h

theorem branch_bound_square (hx : Paced x) (hu : ¬ 3 ∣ x) (hN : 2 ^ 9 * x ≤ N) :
    N * (weight x) ^ 2 ≤ (180000 * 64 ^ 2) * x * (branch N x).card ^ 2 :=
  tree N N x (by omega) hx hu hN

end Square

/-- In the open band (N/3,N), at least sqrt(N)/1024 odd starts meet
both the ordinary and the accelerated clock on their way to 1. -/
theorem square (N : ℕ) (h : 2 ^ 9 ≤ N) :
    N ≤ 2 ^ 20 * (clockBand N).card ^ 2 := by
  by_cases hN : 2 ^ 9 * 5 ≤ N
  · have ht := Square.branch_bound_square Square.paced_five (by decide) hN
    rw [show Square.weight 5 = 60 by decide] at ht
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 60 ^ 2)
    calc
      _ ≤ (180000 * 64 ^ 2) * 5 * (branch N 5).card ^ 2 := ht
      _ ≤ (2 ^ 20 * 60 ^ 2) * (clockBand N).card ^ 2 := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_left (card_le_card (branch_subset N 5)) 2)
      _ = _ := by ring
  · have hp := (branch_pos (N := N) fast_one (by decide) (by simpa using h)).trans_le
      (card_le_card (branch_subset N 1))
    exact (show N ≤ 2 ^ 20 by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos hp 2))

end CollatzLocal.Sprout
end
