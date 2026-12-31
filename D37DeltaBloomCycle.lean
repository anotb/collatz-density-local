module
public import D37DeltaBloomWindow
import Mathlib.Tactic.Linarith

/-! Charge a retained doubling to its two endpoints. Each element of B
can occur once on each side, with the two charges adding up to F. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Decode.Cycle
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def cut (m : ℕ) (B : Finset ℕ) (i : ℕ) :=
  B.filter fun x => x < 3^m ∧ x%27=i ∧ (2*x)%3^m ∈ B

def kept (m : ℕ) (B : Finset ℕ) (i : ℕ) : ℚ := (cut m B i).card

private theorem rotation :
    ∀ i ∈ tritSet, (2*i)%27 ∈ tritSet ∧ (14*((2*i)%27))%27=i := by
  decide +kernel

private def edges (m : ℕ) (B : Finset ℕ) :=
  B.filter fun x => x < 3^m ∧ x%27 ∈ tritSet ∧ (2*x)%3^m ∈ B

private theorem by_tag (m : ℕ) (B : Finset ℕ) (w : ℕ → ℕ) :
    (∑ i ∈ tritSet, kept m B i * (w i:ℚ)) = ∑ x ∈ edges m B, (w (x%27):ℚ) := by
  have h : ∀ x ∈ edges m B, x%27 ∈ tritSet := fun _ hx => (mem_filter.mp hx).2.2.1
  rw [← sum_fiberwise_of_maps_to (g:=fun x => x%27) h]
  refine sum_congr rfl fun i hi => ?_
  have eq : (edges m B).filter (fun x => x%27=i) = cut m B i := by
    ext x
    simp only [edges,cut,mem_filter]
    constructor
    · rintro ⟨⟨hB,hm,_,hr⟩,he⟩
      exact ⟨hB,hm,he,hr⟩
    · rintro ⟨hB,hm,he,hr⟩
      exact ⟨⟨hB,hm,he.symm ▸ hi,hr⟩,he⟩
  rw [eq,kept,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2.2.1]

theorem move {m : ℕ} (hm : 3 ≤ m) (B : Finset ℕ) (w f : ℕ → ℕ) (F : ℕ)
    (hf : ∀ i ∈ tritSet, f i ≤ 18*w i ∧ 18*w i + f ((14*i)%27) = F+f i) :
    (∑ i ∈ tritSet, kept m B i * (w i:ℚ)) ≤ (B.card:ℚ)/18 * F := by
  let g (x : ℕ) : ℚ := if x%27 ∈ tritSet then f ((14*(x%27))%27) else 0
  let T (x : ℕ) := (2*x)%3^m
  have lo (x : ℕ) : 0 ≤ g x := by
    unfold g
    split <;> positivity
  have hi (x : ℕ) : 0 ≤ (F:ℚ) - g x := by
    apply sub_nonneg.mpr
    unfold g
    split
    · rename_i hx
      obtain ⟨h₁,h₂⟩ := hf _ hx
      exact_mod_cast (show f ((14*(x%27))%27) ≤ F by omega)
    exact Nat.cast_nonneg _
  have inj : Set.InjOn T (↑(edges m B) : Set ℕ) := by
    intro x hx y hy e
    have hc : Nat.Coprime (3^m) 2 := (by decide : Nat.Coprime 3 2).pow_left m
    have h : x ≡ y [MOD 3^m] := Nat.ModEq.cancel_left_of_coprime hc e
    change x%3^m=y%3^m at h
    rwa [Nat.mod_eq_of_lt (mem_filter.mp hx).2.1,Nat.mod_eq_of_lt (mem_filter.mp hy).2.1] at h
  have inside : (edges m B).image T ⊆ B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2.2.2
  have price (x : ℕ) (hx : x ∈ edges m B) :
      18*(w (x%27):ℚ) = ((F:ℚ)-g x) + g (T x) := by
    have e := (mem_filter.mp hx).2.2.1
    obtain ⟨h₁,h₂⟩ := rotation _ e
    have tag : T x % 27 = (2*(x%27))%27 := by
      unfold T
      rw [Nat.mod_mod_of_dvd _ (show 27 ∣ 3^m from pow_dvd_pow 3 hm),Nat.mul_mod 2 x 27]
    have hw : 18*(w (x%27):ℚ) + f ((14*(x%27))%27) = F+(f (x%27):ℚ) := by
      exact_mod_cast (hf _ e).2
    simp only [g,tag,ite_eq_left e,ite_eq_left h₁,h₂]
    linarith only [hw]
  have paid : 18*(∑ x ∈ edges m B, (w (x%27):ℚ)) ≤ (B.card:ℚ)*F := by
    calc
      _ = (∑ x ∈ edges m B, ((F:ℚ)-g x)) + ∑ y ∈ (edges m B).image T, g y := by
        rw [mul_sum,sum_image inj,← sum_add_distrib]
        exact sum_congr rfl price
      _ ≤ (∑ x ∈ B, ((F:ℚ)-g x)) + ∑ y ∈ B, g y :=
        add_le_add (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun x _ _ => hi x))
          (sum_le_sum_of_subset_of_nonneg inside (fun y _ _ => lo y))
      _ = _ := by rw [sum_sub_distrib,sub_add_cancel,sum_const,nsmul_eq_mul]
  rw [by_tag]
  linarith only [paid]

#print axioms move
end CollatzLocal.Narrow.DensityRoute.Port.Decode.Cycle
end
