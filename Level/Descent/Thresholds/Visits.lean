module

public import Level.Descent.Thresholds.Bounds

/-! First visits below fixed thresholds, with the ordinary map written out. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Filter Topology Finset

open Classical in
theorem visits_386 :
    ∃ p : ℝ, 51405 / 100000 < p ∧ ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
        0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) ∧
        (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) < 2 ^ 386
        }) : ℝ) / N) atTop (𝓝 p) := improved_386

open Classical in
theorem visits_512 :
    ∃ p : ℝ, 994877 / 1000000 < p ∧ ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
        0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) ∧
        (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) < 2 ^ 512
        }) : ℝ) / N) atTop (𝓝 p) := improved_512

open Classical in
theorem visits_565 :
    ∃ p : ℝ, 99901 / 100000 < p ∧ ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
        0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) ∧
        (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) < 2 ^ 565
        }) : ℝ) / N) atTop (𝓝 p) := improved_565

open Classical in
theorem visits_640 :
    ∃ p : ℝ, 999671 / 1000000 < p ∧ ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
        0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) ∧
        (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[t] (u * i + r) < 2 ^ 640
        }) : ℝ) / N) atTop (𝓝 p) := improved_640

end CollatzLocal.Descent.Record
end
