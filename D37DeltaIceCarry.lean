module
public import D37Wall29Count
public import Level.Five.GateNarrowProfileProduct
public import Level.Five.GateNarrowProfileInterval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A pair of corrections can choose the thirteen highest binary digits
as well as pay the carry from one row on the other fifty-one digits. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real
open scoped Pointwise
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 500000

theorem wide_pair {M A D o l c x y s : ℤ} {T : Finset ℤ}
    (hm : 0 < M) (had : A*D = M) (hc : 4601 ≤ c) (hl : 6*c + 26 < l)
    (cover : ∀ t : ℤ, 0 ≤ t → t < l → ∃ u ∈ T, ∃ v ∈ T, u+v = o+D*t)
    (hx : 0 ≤ x ∧ x < 8192*M) (hy : 0 ≤ y ∧ y < 8192*M)
    (hs : -(M*c) ≤ s ∧ s ≤ M)
    (he : x + s ≡ y [ZMOD M]) :
    ∃ u ∈ T, ∃ v ∈ T, y = x + s + (-(A*u)) + (A*(o+D*(8192+c))-A*v) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp he
  have hk1 : k < 8192+c := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith
  have hk2 : -8193 < k := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith
  obtain ⟨u,hu,v,hv,h⟩ := cover (8192+c-k) (by omega) (by omega)
  refine ⟨u,hu,v,hv,?_⟩
  have e := congrArg (fun z => A*z) h
  change A*(u+v) = A*(o + D*(8192+c-k)) at e
  rw [mul_add A o, ← mul_assoc,had] at e
  have ea : A*(o + D*(8192+c)) = A*o+M*(8192+c) := by
    rw [mul_add A o,← mul_assoc,had]
  rw [ea]
  linarith only [e,hk]

def wideOffset (o b c : ℕ) : ℤ := o+2^b*(8192+(c:ℤ))

def wideSet (b o c : ℕ) (S : Finset ℕ) (T : Finset ℤ) :=
  T + scale (51-b) (repair S 0) + scale (51-b) (repair S (wideOffset o b c))

variable {c z a' ζ o b l : ℕ} {S : Finset ℕ} {U : Finset ℤ}
theorem Correction.wide {x y : ℕ} (h : Correction z a' ζ o b l S) (hb : b ≤ 51)
    (hc : 4601 ≤ c) (hl : 6*c+26 < l)
    (hU : Bounded 51 U c 1)
    (hx : x < 2^64) (hy : y < 2^64) (hxy : shifts 51 U x y) :
    (y:ℤ)-x ∈ wideSet b o c S U := by
  obtain ⟨s,hs,hxy⟩ := hxy
  have hm : (2:ℤ)^(51-b) * 2^b = 2^51 := by rw [← pow_add,Nat.sub_add_cancel hb]
  have hd (t : ℤ) (ht : 0 ≤ t) (htl : t < (l:ℤ)) :
      ∃ u ∈ S.image (fun i : ℕ => (i:ℤ)), ∃ v ∈ S.image (fun i : ℕ => (i:ℤ)),
        u + v = (o:ℤ) + 2^b*t := by
    obtain ⟨u,hu,v,hv,he⟩ := h.sums t.toNat (by omega)
    refine ⟨u,mem_image_of_mem _ hu,v,mem_image_of_mem _ hv,?_⟩
    have hh := congrArg (fun k : ℕ => (k:ℤ)) he
    push_cast at hh
    rwa [Int.toNat_of_nonneg ht] at hh
  have hs' := hU _ hs
  rw [mul_one] at hs'
  obtain ⟨u,hu,v,hv,he⟩ := wide_pair (by positivity) hm (c:=(c:ℤ))
    (by exact_mod_cast hc) (by exact_mod_cast hl) hd ⟨by positivity,by norm_num at hx ⊢; omega⟩
    ⟨by positivity,by norm_num at hy ⊢; omega⟩ hs' hxy
  obtain ⟨u,huS,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hvS,rfl⟩ := mem_image.mp hv
  refine mem_add.mpr ⟨_,mem_add.mpr ⟨_,hs,_,mem_image_of_mem _ (mem_image_of_mem _ huS),rfl⟩,
    _,mem_image_of_mem _ (mem_image_of_mem _ hvS),?_⟩
  dsimp [wideOffset]
  linarith only [he]

#print axioms wide_pair
#print axioms Correction.wide
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
