module
public import D37TrimGeom
public import D37CurvatureLite
public import D37OpenLiteResolve

/-! A prefix of free low digits obtained from full periods of the old
ternary coordinate. Each pair of low digits rotates the high coordinate. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Trim
open Finset _root_.CollatzLocal.Narrow.LiftReplay Bellman
open scoped Pointwise
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open Gauss
variable {d m n : ℕ}

private theorem cover {c : ℕ} (h : Nat.Coprime (2^d) c)
    (i j : ℕ) (hj : j < 2^d) :
    ∃ l < 2^d, j ≡ c*l+i [MOD 2^d] := by
  let f := fun a => (c*a+i)%2^d
  have hin : Set.InjOn f ↑(range (2^d)) := by
    intro a ha b hb he
    have hk : c*a ≡ c*b [MOD 2^d] := Nat.ModEq.add_right_cancel' i he
    exact (Nat.ModEq.cancel_left_of_coprime h hk).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have hs : (range (2^d)).image f ⊆ range (2^d) := by
    intro z hz
    obtain ⟨l,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  have he := eq_of_subset_of_card_le hs (card_image_of_injOn hin).symm.le
  obtain ⟨l,hl,he'⟩ := mem_image.mp (show j ∈ (range (2^d)).image f from he.symm ▸ mem_range.mpr hj)
  exact ⟨l,mem_range.mp hl, (Nat.mod_eq_of_lt hj).trans he'.symm⟩

def free (n d : ℕ) (F : ℕ → Prop) (T : ℕ) :=
  ∃ l < 2^d, ∃ H, F H ∧ T = 3^14*3^(n-1)*l + 2^d*H

theorem free_expand {F : ℕ → Prop} {a : ℝ} (ha : 0 ≤ a)
    (h : Expands (shift a) (range (2^m))
      (fun i j => ∃ H, F H ∧ j ≡ i+H [MOD 2^m])) (n d : ℕ) :
    Expands (shift a) (range (2^(d+m)))
      (fun i j => ∃ T, free n d F T ∧ j ≡ i+T [MOD 2^(d+m)]) := by
  suffices g : Expands (shift a) (range (2^(d+m))) (Along (free n d F) 0 (d+m) 0) by
    apply g.mono
    rintro i _ j _ ⟨T,hT,he⟩
    exact ⟨T,hT,by simpa only [pow_zero,one_mul,zero_add,add_comm T i] using he⟩
  apply Bellman.cut_product ha
  intro b z _ _ hb
  let E := fun K => ∃ l < 2^d, K = 3^14*3^(n-1)*l
  refine ⟨E,?_,?_⟩
  · apply Bellman.full
    intro i _ j hj
    have hc : Nat.Coprime (2^d) (3^14*3^(n-1)) := by
      rw [← pow_add]
      exact ((show Nat.Coprime 2 3 by decide).pow_left d).pow_right _
    obtain ⟨l,hl,he⟩ := cover hc i j hj
    exact ⟨_,⟨l,hl,rfl⟩,by simpa only [pow_zero,one_mul,zero_add] using he⟩
  · rintro K ⟨l,hl,rfl⟩
    refine ⟨_,Nat.ModEq.refl _,?_⟩
    have hz : z ≤ a := by nlinarith
    have hw := h.weaken ⟨0,mem_range.mpr (by positivity)⟩ (fun x _ => shift_le hz x)
    apply hw.mono
    rintro i _ j _ ⟨H,hH,he⟩
    rw [zero_add]
    exact ⟨_,⟨l,hl,H,hH,rfl⟩,displaced he⟩

#print axioms free_expand

end CollatzLocal.Narrow.DensityRoute.Port.Trim
end
