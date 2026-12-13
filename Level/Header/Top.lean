module

public import Level.Header.Shift

/-!
# The last binary positions

Use one freely chosen position below three fixed positions, then fill
six leading positions. A common reference is obtained by putting the
free position at the upper end. Each move changes the indicated bit.
-/

@[expose] public section
namespace FourRoute.Wide

def Small (m D : ℕ) (z y t : ℤ) : Prop :=
  IsShift D z y t ∧ 0 ≤ cost D z y t ∧ cost D z y t ≤ Q * 2 ^ (m+33)

theorem Small.diff {m D : ℕ} {z y a b : ℤ}
    (ha : Small m D z y a) (hb : Small m D z y b) :
    |a - b| ≤ (2 : ℤ) ^ (m + 33) := by
  obtain ⟨_, ha0, ha1⟩ := ha
  obtain ⟨_, hb0, hb1⟩ := hb
  unfold cost Q at ha0 ha1 hb0 hb1
  rw [abs_le]
  omega

variable {m D : ℕ} {z : ℤ}

private theorem top_one (h : Book) (hD : m + 40 ≤ D) (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    {i : ℕ} (hi : i ≤ m) :
    ∃ t a, Small m D z y t ∧ cost D z y t = 19683 * 2 ^ i + 2 ^ (m+1) * a := by
  let s : ℤ := 2 ^ (m+3) + 3 * (2 ^ (m+2) + 3 * (2 ^ (m+1) + 3 * 2 ^ i))
  have hs : Row 4 (m+4) s :=
    Row.cons (by omega : m + 3 < m + 4)
      (Row.cons (by omega : m + 2 < m + 3) (Row.cons (by omega : m + 1 < m + 2)
        (Row.cons (by omega : i < m+1) (.nil _))))
  obtain ⟨v, t, hv, ht⟩ := complete (D := D) h.high (by decide)
    (by omega : 1 ≤ m+4) hz y s
  have hc : IsShift D z y t := by
    rw [IsShift, ht]
    exact (hv.join hs).raise (by omega)
  refine ⟨t, 8 * v + 13851, ⟨hc, hc.bounds.1, ?_⟩, ?_⟩
  · rw [ht, Q, pow_add, pow_add]
    have hu := mul_le_mul_of_nonneg_right hv.bounds.2 (by positivity : (0 : ℤ) ≤ 2 ^ m)
    have h' := hs.bounds.2
    rw [pow_add] at h'
    linarith only [hu, h', (by positivity : (0 : ℤ) ≤ 2 ^ m)]
  · rw [ht]
    unfold s
    simp only [pow_add]
    ring

/-- One reference works for all bit positions and all mark counts. -/
theorem high_choices (h : Book) (hD : m + 40 ≤ D) (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) :
    ∃ b : ℤ, Small m D z y b ∧ (2 : ℤ) ^ m ∣ cost D z y b ∧
      ∀ i < m, ∃ t c : ℤ, Small m D z y t ∧ Odd c ∧
        cost D z y t - cost D z y b = 2 ^ i * c := by
  obtain ⟨b, a, hb, he⟩ := top_one h hD hz y (le_refl m)
  refine ⟨b, hb, ⟨19683 + 2 * a, ?_⟩, ?_⟩
  · rw [he, pow_succ]
    ring
  intro i hi
  obtain ⟨t, d, ht, e⟩ := top_one h hD hz y hi.le
  have hmi : m = i + 1 + (m - (i+1)) := by omega
  let p : ℤ := 2 ^ (m - (i+1))
  have hp : (2 : ℤ) ^ m = 2 ^ i * 2 * p := by
    unfold p
    rw [← pow_succ, ← pow_add, ← hmi]
  refine ⟨t, 19683 + 2 * p * (2 * d - 19683 - 2 * a), ht,
    ⟨9841 + p * (2 * d - 19683 - 2 * a), by ring⟩, ?_⟩
  rw [e, he, pow_succ, hp]
  ring

end FourRoute.Wide
end
