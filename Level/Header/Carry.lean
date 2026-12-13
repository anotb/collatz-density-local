module

public import Level.Header.Base
public import Level.Family.Code

/-!
# A common translation covering every signed carry

The same list of ten-bit digits works in a ten-letter row. The last
three positions vary and the fourth position is fixed. All members
of each list have the same six leading positions.
-/

@[expose] public section
namespace FourRoute.Wide

open Ten (Tail ten)
variable {D m : ℕ} {z : ℤ}

private theorem common (H : Book) (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hD : m + 52 ≤ D) (C : ℕ) :
    ∃ v : ℤ, ∀ t : Tail, t.ok C → IsShift D z y (v - 2 ^ m * t.u) := by
  let a : ℤ := 2 ^ (m+15) + 3 * 2 ^ m * C
  obtain ⟨u, v, hu, hv⟩ := complete (D := D) H.high (by decide)
    (by omega : 1 ≤ m+16) hz y a
  refine ⟨v, fun t ht => ?_⟩
  obtain ⟨h1,h2,h3,ht⟩ := ht
  have hval : (2 : ℤ) ^ t.a + 3 * 2 ^ t.b + 9 * 2 ^ t.c = (C : ℤ) + 81 * t.u := by
    exact_mod_cast ht
  let b : ℤ := 2 ^ (m + 15) + 3 * (2 ^ (m+t.a) + 3 * (2 ^ (m+t.b) + 3 * 2 ^ (m+t.c)))
  have hb : Row 4 (m + 16) b :=
    .cons (by omega : m+15 < m+16) (.cons (by omega : m+t.a < m+15)
      (.cons (by omega : m+t.b < m+t.a) (.cons (by omega : m+t.c < m+t.b) (.nil _))))
  have he : cost D z y (v - 2 ^ m * t.u) = u * 2 ^ (m+16) + 3 ^ 6 * b := by
    unfold cost Q at hv ⊢
    unfold a at hv
    unfold b
    simp only [pow_add] at hv ⊢
    linear_combination hv - (2187 * (2 : ℤ) ^ m) * hval
  rw [IsShift, he]
  exact (hu.join hb).raise (by omega)

theorem digit (H : Book) (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) (hD : m + 52 ≤ D) :
    ∃ v : ℤ, ∀ a : ℤ, 0 ≤ a → a < 1024 → SumShift 4 D z y (v + 2 ^ m * a) := by
  obtain ⟨x, hx⟩ := common H hz y hD 79
  obtain ⟨b, hb⟩ := common H hz y hD 169
  obtain ⟨c, hc⟩ := common H hz y hD 376
  obtain ⟨f, hf⟩ := common H hz y hD 19
  refine ⟨x + b + c + f - 1123 * 2 ^ m, fun a ha ha' => ?_⟩
  obtain ⟨u, v, w, t, h1, h2, h3, h4, he⟩ := ten a.toNat (by omega)
  have he' : (u.u : ℤ) + v.u + w.u + t.u + a = 1123 := by omega
  have hz0 : SumShift 0 D z y 0 := ⟨fun _ => 0, fun _ hi => (Nat.not_lt_zero _ hi).elim, by simp⟩
  have hm := (((hz0.snoc (hx u h1)).snoc (hb v h2)).snoc (hc w h3)).snoc (hf t h4)
  convert hm using 1
  linear_combination (2 : ℤ) ^ m * he'

private theorem chunks (H : Book) (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (k : ℕ) (hD : m + 10 * k + 42 ≤ D) :
    ∃ b : ℤ, ∀ c : ℤ, 0 ≤ c → c < 2 ^ (10 * k) →
      SumShift (4 * k) D z y (b + 2 ^ m * c) := by
  induction k with
  | zero =>
    refine ⟨0, fun c hc hl => ?_⟩
    have h0 : c = 0 := by norm_num at hl; omega
    simp only [h0, mul_zero, add_zero]
    exact ⟨fun _ => 0, fun _ hi => (Nat.not_lt_zero _ hi).elim, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := digit H hz y (by omega : m + 10 * k + 52 ≤ D)
    refine ⟨b + v, ?_⟩
    intro c hc hl
    rw [Nat.mul_succ, pow_add, show (2 : ℤ) ^ 10 = 1024 by decide] at hl
    have hp : 0 < (2 : ℤ) ^ (10 * k) := by positivity
    have hd : c / 2 ^ (10 * k) < (1024 : ℤ) := by
      rwa [Int.ediv_lt_iff_lt_mul hp, mul_comm (1024 : ℤ)]
    have hg := hv _ (Int.ediv_nonneg hc hp.le) hd
    have hx := hb _ (Int.emod_nonneg c hp.ne') (Int.emod_lt_of_pos c hp)
    have he := Int.emod_add_mul_ediv c ((2 : ℤ) ^ (10 * k))
    rw [Nat.mul_succ]
    have ht : b + v + 2 ^ m * c =
        (b + 2 ^ m * (c % 2 ^ (10 * k))) +
        (v + 2 ^ (m + 10 * k) * (c / 2 ^ (10 * k))) := by
      rw [pow_add]
      linear_combination -(2 : ℤ) ^ m * he
    rw [ht]
    exact hx.add hg

theorem repairs (H : Book) (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) (hD : m + 92 ≤ D) :
    ∃ b : ℤ, ∀ c : ℤ, |c| < 2 ^ 49 → SumShift 20 D z y (b + 2 ^ m * c) := by
  obtain ⟨u, hu⟩ := chunks (m := m) (D := D) H hz y 5 (by omega)
  refine ⟨u + 2 ^ m * 2 ^ 49, fun c hc => ?_⟩
  obtain ⟨hl, hh⟩ := abs_lt.mp hc
  rw [add_assoc, ← mul_add]
  exact hu _ (by omega) (by norm_num; omega)

end FourRoute.Wide
end
