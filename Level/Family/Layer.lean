module

public import Level.Family.Weight

/-!
# Counting at a fixed inverse depth

Each layer is at a fixed odd distance from 5. Within one layer
the accelerated map recovers the previous vertex
and the power of two. The comparison between consecutive layers
does not require disjointness between different depths.
-/

@[expose] public section
namespace FourRoute.Ten.Tree
open Finset

noncomputable def layer (X j : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter fun u => Odd u ∧ ¬3 ∣ u ∧ ∃ E, Trace 5 u j E

theorem mem_layer {X j u : ℕ} : u ∈ layer X j ↔
    u < X ∧ Odd u ∧ ¬3 ∣ u ∧ ∃ E, Trace 5 u j E := by
  classical
  simp only [layer, mem_filter, mem_range]

theorem tip {X : ℕ} (hx : 5 < X) : 5 ∈ layer X 0 := by
  exact mem_layer.mpr ⟨hx, ⟨2, rfl⟩, by decide, 0,
    Trace.refl (by decide : 0 < 5)⟩

def output (p : ℕ × ℕ) : ℕ := child p.1 (p.2 + 1)
def edges (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ range 16).filter fun p => Legal p.1 (p.2 + 1)

theorem output_inj {A : Finset ℕ} (ho : ∀ u ∈ A, Odd u) :
    Set.InjOn output (edges A : Set (ℕ × ℕ)) := by
  rintro ⟨u,i⟩ hu ⟨v,j⟩ hv he
  obtain ⟨hu', hi⟩ := mem_filter.mp hu
  obtain ⟨hv', hj⟩ := mem_filter.mp hv
  have hu0 := ho u (mem_product.mp hu').1
  have hv0 := ho v (mem_product.mp hv').1
  change Legal u (i+1) at hi
  change Legal v (j+1) at hj
  change child u (i+1) = child v (j+1) at he
  have he' : u = v := (child_step hu0 (by omega) hi).symm.trans
    ((congrArg collatzAccel he).trans (child_step hv0 (by omega) hj))
  subst v
  have hp : 2 ^ (i+1) * u = 2 ^ (j+1) * u := by
    rw [← relation hi, ← relation hj, he]
  have heq := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (Nat.eq_of_mul_eq_mul_right hu0.pos hp)
  rw [show i = j by omega]

theorem lift_mass {X j : ℕ} {A : Finset ℕ} (ha : A ⊆ layer X j)
    (hs : ∀ u ∈ A, 2 ^ 16 * u < X) :
    1.01 * ∑ u ∈ A, wt u ≤ ∑ u ∈ layer X (j+1), wt u := by
  have ho : ∀ u ∈ A, Odd u := fun _ hu => (mem_layer.mp (ha hu)).2.1
  have hsub : (edges A).image output ⊆ layer X (j+1) := by
    intro x hx
    obtain ⟨⟨u,i⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hu, hi⟩ := mem_product.mp hp
    change Legal u (i+1) at he
    have hi' : i + 1 ≤ 16 := mem_range.mp hi
    have hodd := odd_child (by omega) he
    obtain ⟨_, _, _, E, ht⟩ := mem_layer.mp (ha hu)
    refine mem_layer.mpr ⟨?_, hodd, he.2, E + (i+1), ht.letter (by omega) hodd (relation he)⟩
    change child u (i+1) < X
    have h2 := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hi')
    have h3 := relation he
    have h4 := hs u hu
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => wt_nonneg u))
  rw [sum_image (output_inj ho), edges, sum_filter, sum_product, mul_sum]
  exact sum_le_sum fun u h => expand (ho u h).pos

end FourRoute.Ten.Tree
end
