module
public import D37LiteCore
public import D37OpenCore
public import D37OpenRank

/-! Coarse input cells for an arbitrary rank-50 entrance. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Lite

open Finset Opening CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def Good (G : Finset ℕ) (q w x : ℕ) : Prop :=
  8192 * #{j ∈ range (3^(1560-q)) | x + 3^(q+50)*j ∉ G} ≤ w * 3^(1560-q)

noncomputable def Coarse (G : Finset ℕ) (q w : ℕ) : Finset ℕ := by
  classical
  exact (range (3^(q+50))).filter (Good G q w)

def Seed (G : Finset ℕ) : Prop :=
  ∀ i < count, ∀ a : ℕ, a = 1 ∨ a = 2 →
    ∃ A : Finset ℕ, 3^(qOf i + 49) * ppm i ≤ 1000000 * A.card ∧
      ∀ x ∈ A, x < 3^(qOf i+50) ∧ x % 3 = a ∧ Good G (qOf i) (wOf i) x

variable {q i n m x y c d k b w R C : ℕ} {A G : Finset ℕ}

theorem mem_coarse : x ∈ Coarse G q w ↔ x < 3^(q+50) ∧ Good G q w x := by
  classical
  simp only [Coarse,mem_filter,mem_range]


#print axioms Seed
#print axioms mem_coarse

end CollatzLocal.Narrow.DensityRoute.Port.Lite
end
