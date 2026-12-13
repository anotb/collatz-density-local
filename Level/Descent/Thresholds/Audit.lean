module

public import Level.Descent.Thresholds.Test

/-! Ordinary visits at seven fixed thresholds and a separate conditional test for convergence. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Filter Topology Finset

open Classical in
theorem ordinary_433 :
    ∃ p : ℝ, 508730 / 1000000 < p ∧ ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
        0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) ∧
        (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) < 2 ^ 433
        }) : ℝ) / N) atTop (𝓝 p) := below_433

open Classical in
theorem ordinary_640 :
    ∃ p : ℝ, 999071 / 1000000 < p ∧ ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
        0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) ∧
        (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) < 2 ^ 640
        }) : ℝ) / N) atTop (𝓝 p) := below_640

open Classical in
theorem reaches_one_test :
    ∃ p : ℝ,
      (∀ u r : ℕ, r < u →
        Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
          collatz^[t] (u * i + r) = 1}) : ℝ) / N) atTop (𝓝 p)) ∧
      ∀ L D : ℕ, 999071 / 1000000 - 47342000 *
        (∑ z ∈ unresolved L D, (1 : ℝ) / z) < p := by
  obtain ⟨p,hp,h⟩ := finite_weight
  refine ⟨p,lanes stable_settles hp,fun L D => ?_⟩
  have he := h L D
  unfold harm at he
  linarith only [he]

open Classical in
theorem sufficient_weight (L D : ℕ)
    (h : (∑ z ∈ unresolved L D, (1 : ℝ) / z) ≤ 1 / 10 ^ 8) :
    ∃ p : ℝ, 1 / 2 < p ∧ ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
        collatz^[t] (u * i + r) = 1}) : ℝ) / N) atTop (𝓝 p) := by
  obtain ⟨p,ht,hp⟩ := reaches_one_test
  exact ⟨p,by linarith only [h,hp L D],ht⟩

end CollatzLocal.Descent.Record
end
