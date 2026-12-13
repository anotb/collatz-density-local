module

public import Level.Descent.Landings.Target
public import Level.Descent.Landings.Eventual

/-!
# Natural densities for first entry and for meeting a prescribed orbit

The limiting proportions are unchanged when the sample is restricted
to a fixed arithmetic progression. All thresholds are allowed.
-/

@[expose] public section
namespace CollatzLocal.Ceiling
open Finset Filter Topology

open Classical in
/-- One natural density for all progressions, including the full sample. -/
def CommonDensity (F : ℕ → Prop) (p : ℝ) : Prop :=
  ∀ u r : ℕ, 0 < u →
    Tendsto (fun N : ℕ => ((#{i ∈ range N | F (u * i + r)}) : ℝ) / N) atTop (𝓝 p)

open Classical in
private theorem lower {F : ℕ → Prop} {p : ℝ} {B K : ℕ}
    (h : Tendsto (fun N : ℕ => ((#{n ∈ range N | F n}) : ℝ) / N) atTop (𝓝 p))
    (hc : ∀ N, B ≤ N → N ≤ K * #{n ∈ range N | F n}) :
    1 ≤ (K : ℝ) * p := by
  apply ge_of_tendsto (h.const_mul (K : ℝ))
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  change 1 ≤ (K : ℝ) * (↑(#{n ∈ range N | F n}) / N)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < N), one_mul]
  exact_mod_cast hc N hN

variable {b B M x : ℕ}

/-- A density version of the orbit-sharing heuristic in Remark 1.4 of
Tao's almost-boundedness paper. The two paths may arrive at different dates. -/
theorem meeting_density (hx : 0 < x) (hs : ∀ j : ℕ, M ≤ collatz^[j] x) :
    ∃ p : ℝ, CommonDensity (Joins M x) p ∧ 0 < p ∧
      1 ≤ ((2 ^ (3746232315 : ℕ) * rim x : ℕ) : ℝ) * p := by
  classical
  obtain ⟨p,hp,hprog⟩ := Narrow.cutoff_density (joins_stable M x)
  have hl := lower (K := 2 ^ (3746232315 : ℕ) * rim x)
    (B := 2 ^ (4269617743 : ℕ) * rim x) hp (fun _ hn => join_mass hx hs hn)
  exact ⟨p,hprog,pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hl) (Nat.cast_nonneg _),hl⟩

private theorem impossible {p : ℝ} (hp : CommonDensity (AtSite B b) p) (hb : b ≤ B)
    (h : ¬(B < 2 * b ∧ ¬ 3 ∣ b)) : p = 0 := by
  classical
  have hn (i : ℕ) : ¬ AtSite B b (2 * i + (B * 2 + 1)) := by
    intro hi
    exact h (site_possible (Nat.odd_iff.mpr (by omega)) (by omega) hb hi)
  have ht := hp 2 (B * 2 + 1) (by decide)
  have he (N : ℕ) : #{i ∈ range N | AtSite B b (2 * i + (B * 2 + 1))} = 0 := by
    simp [hn]
  simp only [he, Nat.cast_zero, zero_div] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The landing distribution may miss a positive mass of starts that
never cross. Among the sites in the interval its support is exact. -/
theorem first_entry_density (hb : b ≤ B) :
    ∃ p : ℝ, CommonDensity (AtSite B b) p ∧
      (0 < p ↔ B < 2 * b ∧ ¬ 3 ∣ b) ∧
      (B < 2 * b → ¬ 3 ∣ b →
        1 ≤ ((2 ^ (3746232315 : ℕ) * (22 * b) : ℕ) : ℝ) * p) := by
  classical
  obtain ⟨p,hp,hprog⟩ := Narrow.cutoff_density (site_stable hb)
  have hl (hB : B < 2 * b) (hu : ¬ 3 ∣ b) :=
    lower (K := 2 ^ (3746232315 : ℕ) * (22 * b))
      (B := 2 ^ (4269617743 : ℕ) * (22 * b)) hp (fun _ hn => site_mass hb hB hu hn)
  refine ⟨p,hprog,⟨?_,?_⟩,hl⟩
  · intro hpos
    by_contra h
    exact hpos.ne' (impossible hprog hb h)
  · rintro ⟨hB, hu⟩
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (hl hB hu)) (Nat.cast_nonneg _)

end CollatzLocal.Ceiling
end
