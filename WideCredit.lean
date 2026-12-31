module
public import WideRead

/-!
# Lifting a smaller credit cap to the thirteen-credit clock

A vertex holding c local credits may choose the best label available
at any level j ≤ c in the smaller table. After each permitted step the
label required by the smaller table is still affordable. This avoids
any monotonicity hypothesis on its weights.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide
open Finset

variable {m e C f L U : ℕ} {p : Prices m e} {w : ℕ → ℕ → ℕ}

def reduced (p : Prices m e) (C : ℕ) (w : ℕ → ℕ → ℕ) (c z : ℕ) : Prop :=
  268435456 * w c (3*z) ≤
    p.a * w (min C (c+2)) (12*z+1) ∧
  268435456 * w c (3*z+1) ≤
    p.a * w (min C (c+2)) (12*z+5) +
    (if c = 0 then 0 else p.b * w c (4*z+1)) ∧
  268435456 * w c (3*z+2) ≤
    p.a * w (min C (c+2)) (12*z+9) +
    (if c = 0 then 0 else p.d * w (c-1) (2*z+1))

def best (C : ℕ) (w : ℕ → ℕ → ℕ) (c z : ℕ) :=
  (range (min C c + 1)).sup fun j => w j z

private theorem attains (C : ℕ) (w : ℕ → ℕ → ℕ) (c z : ℕ) :
    ∃ j, j ≤ C ∧ j ≤ c ∧ best C w c z = w j z := by
  obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup (range (min C c+1))
    ⟨0,mem_range.mpr (by omega)⟩ (fun j => w j z)
  have := mem_range.mp hj
  exact ⟨j,by omega,by omega,eq⟩

private theorem accepts (C : ℕ) (w : ℕ → ℕ → ℕ) {c j : ℕ} (hj : j ≤ C) (hc : j ≤ c)
    (z : ℕ) : w j z ≤ best C w c z :=
  Finset.le_sup (f:=fun i => w i z) (mem_range.mpr (by omega : j < min C c+1))

private theorem extended (cap : C ≤ 13) (rows : ∀ c z, c ≤ C → reduced p C w c z)
    (c z : ℕ) : row p (best C w) c z := by
  have rise {j : ℕ} (hj : j ≤ c) (y : ℕ) :
      p.a*w (min C (j+2)) y ≤ p.a*best C w (min 13 (c+2)) y :=
    Nat.mul_le_mul_left _ (accepts C w (min_le_left ..) (by omega) y)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨j,hj,hc,he⟩ := attains C w c (3*z)
    rw [he]
    exact (rows j z hj).1.trans (rise hc _)
  · obtain ⟨j,hj,hc,he⟩ := attains C w c (3*z+1)
    rw [he]
    refine (rows j z hj).2.1.trans (Nat.add_le_add (rise hc _) ?_)
    by_cases h : j = 0
    · rw [ite_eq_left h]
      exact Nat.zero_le _
    rw [ite_eq_right h,ite_eq_right (by omega : c ≠ 0)]
    exact Nat.mul_le_mul_left _ (accepts C w hj hc _)
  · obtain ⟨j,hj,hc,he⟩ := attains C w c (3*z+2)
    rw [he]
    refine (rows j z hj).2.2.trans (Nat.add_le_add (rise hc _) ?_)
    by_cases h : j = 0
    · rw [ite_eq_left h]
      exact Nat.zero_le _
    rw [ite_eq_right h,ite_eq_right (by omega : c ≠ 0)]
    exact Nat.mul_le_mul_left _ (accepts C w (by omega) (by omega) _)

theorem enlarge (hl : 1 ≤ C) (hu : C ≤ 13)
    (tip : 0 < w 1 5) (root : U ≤ f * w 1 5)
    (lo : ∀ z, L ≤ w 0 z) (hi : ∀ j z, j ≤ C → w j z ≤ U)
    (rows : ∀ c z, c ≤ C → reduced p C w c z) :
    Support p f L U := by
  have rt := accepts C w hl (le_refl 1) 5
  have high (j z : ℕ) : best C w j z ≤ U := by
    obtain ⟨b,hb,_,he⟩ := attains C w j z
    exact he.trans_le (hi b z hb)
  refine ⟨best C w,⟨tip.trans_le rt,?_,fun c z _ => extended hu rows c z⟩,
    fun z => (lo z).trans (accepts C w (Nat.zero_le _) le_rfl _),fun c z _ => high c z⟩
  intro c z _
  exact (high c z).trans (root.trans (Nat.mul_le_mul_left _ rt))

#print axioms enlarge
end CollatzLocal.Narrow.RangePlus.Wide
end
