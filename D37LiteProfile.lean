module
public import D37LiteGeom
public import D37LiteReplay

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Lite

open Finset _root_.CollatzLocal.Narrow.LiftReplay
open scoped Pointwise
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {p n x : ℕ}

theorem component (h : Proper p) (j : ℕ) : slot p j < terms p := by
  unfold slot
  split
  · assumption
  · exact h.1

theorem weighted (h : Proper p) (v : ℕ → ℕ) :
    (model p).total (fun j => v (slot p j)) = wsum p v (terms p) := by
  have hcases : terms p = 1 ∨ terms p = 2 ∨ terms p = 3 ∨ terms p = 4 ∨ terms p = 5 := by
    have := h.1
    have := h.2.1
    omega
  rcases hcases with he|he|he|he|he <;>
    simp [Profile.total,model,slot,num,wsum,he]

theorem mass_eq (h : Proper p) : (model p).mass = mass p :=
  (weighted h (fun _ => 1)).trans h.2.2.2.symm

theorem mass_pos (h : Proper p) : 0 < (model p).mass :=
  by rw [mass_eq h]; exact lt_of_lt_of_le (by decide : 0 < 2) h.2.2.1

theorem single {i a : ℕ} (ha : Encoded p) (hn : n = old p)
    (hi : i=1 ∨ i=2) (hz : a < 3^(degree p)) :
    ∃ y : ℕ → ℕ, (∀ j, y j = 1 ∨ y j = 2) ∧
      Single meshData (model p) n (pile p n i a y) := by
  subst n
  obtain ⟨y,hy,R,u,d,hu,hr,he⟩ := ha i hi a hz
  refine ⟨y,hy,?_⟩
  intro X j hj
  change j < 8192 at hj
  have hm : 317*old p + 6000 ≤ 200*mWidth (old p) := by unfold mWidth; omega
  exact Gauss.cyclic_growth hm hr hu he
    (Normal.normal_table (by omega : j < 15325)).1
    (Normal.normal_table (by omega : j - shift p < 15325)).2 X

theorem pow_swap (a k : ℕ) : (a ^ k) ^ 65536 = (a ^ 65536) ^ k := by
  rw [← pow_mul, ← pow_mul, mul_comm]

theorem ordered (i : ℕ) (hi : i < 8192) : Normal.lower i ≤ Normal.upper i := by
  have hp := pow_pos (Gauss.cdf_pos (6 - (i : ℝ) / 512)) 65536
  obtain ⟨ha,hb⟩ := Normal.normal_table (by omega : i < 15325)
  apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
  exact (mul_le_mul_iff_right₀ hp).mp (ha.trans hb)

theorem proper_of_legal (h : legal p = true) : Proper p := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

#print axioms proper_of_legal
#print axioms weighted
#print axioms mass_eq
#print axioms single
#print axioms ordered

end CollatzLocal.Narrow.DensityRoute.Port.Lite
end
