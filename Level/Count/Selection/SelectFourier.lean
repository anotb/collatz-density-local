module

public import Level.Count.Comparison.ErrorTriangle
public import Level.Count.Selection.SelectDual
public import CollatzPosDens.Mixing.MxFiberSize
public import CollatzPosDens.Mixing.MxDftReduction
public import CollatzPosDens.Characters.FxCharacterAbs

/-!
# Fourier amplitudes on a prescribed low-trit cylinder

The character acquires one constant phase from the native address.
Its modulus cancels. The two probability normalisations differ by
a factor 3^p, the reciprocal measure of that cylinder.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens Five

variable {p d k : ℕ} {a : ℕ}

theorem select_fiber_sum {α : Type*} [AddCommMonoid α]
    (g : ResidueGroup (d + p) → α)
    (hs : ∀ y, g y ≠ 0 → residueReduction (Nat.le_add_left p d) y = ↑a) :
    ∑ y, g y = ∑ x : ResidueGroup d, g (↑(a + 3 ^ p * x.val : ℕ)) := by
  have hb := bijOn_add_three_pow_mul_residueReduction_fiber (Nat.le_add_left p d)
    (↑a : ResidueGroup (d + p))
  have hlt (x : ResidueGroup d) : x.val ∈ Set.Iio (3 ^ (d + p - p)) := by
    rw [Nat.add_sub_cancel]
    exact val_lt_three_pow x
  rw [← sum_filter_of_ne (p := fun y => residueReduction (Nat.le_add_left p d) y =
    residueReduction (Nat.le_add_left p d) (↑a)) (fun y _ hy =>
      (hs y hy).trans (residueReduction_natCast _ _).symm)]
  symm
  refine sum_nbij (fun x : ResidueGroup d => (↑a : ResidueGroup (d + p)) + ↑(3 ^ p * x.val : ℕ))
    ?_ ?_ ?_ ?_
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _, hb.mapsTo (hlt x)⟩
  · intro x _ y _ h
    exact ZMod.val_injective _ (hb.injOn (hlt x) (hlt y) h)
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := hb.surjOn (mem_filter.mp hy).2
    have h : v < 3 ^ d := by simpa using hv
    exact ⟨↑v, mem_univ _, by simp only [ZMod.val_natCast_of_lt h]⟩
  · intro x _
    rw [Nat.cast_add]

theorem select_fiber_avg (f : ResidueGroup (d + p) → ℝ)
    (hs : ∀ y, f y ≠ 0 → residueReduction (Nat.le_add_left p d) y = ↑a) :
    residueAvg d (fun x => f (↑(a + 3 ^ p * x.val : ℕ))) =
      3 ^ p * residueAvg (d + p) f := by
  rw [residueAvg_def, residueAvg_def, select_fiber_sum f hs, pow_add (3 : ℝ) d p]
  field_simp <;> ring

private theorem select_fiber_phase (ξ : ResidueGroup (d + p)) (x : ResidueGroup d) (a : ℕ) :
    fxChar (d + p) (-(ξ * ↑(a + 3 ^ p * x.val : ℕ))) =
      fxChar (d + p) (-(ξ * ↑a)) *
        fxChar d (-(residueReduction (Nat.le_add_right d p) ξ * x)) := by
  have he : -(ξ * ↑(a + 3 ^ p * x.val : ℕ)) =
      -(ξ * ↑a) + 3 ^ p * (-(ξ * (↑x.val : ResidueGroup (d + p)))) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [he, AddChar.map_add_eq_mul, fxChar_three_pow_mul,
    map_neg (residueReduction (Nat.le_add_right d p)),
    map_mul (residueReduction (Nat.le_add_right d p)),
    residueReduction_natCast, ZMod.natCast_zmod_val]

theorem select_fiber_amp (f : ResidueGroup (d + p) → ℝ)
    (hs : ∀ y, f y ≠ 0 → residueReduction (Nat.le_add_left p d) y = ↑a)
    (ξ : ResidueGroup (d + p)) :
    errorAmp (fun x : ResidueGroup d => f (↑(a + 3 ^ p * x.val : ℕ)))
        (residueReduction (Nat.le_add_right d p) ξ) =
      3 ^ p * errorAmp f ξ := by
  have he :
      fxDft (d + p) (fun y => (f y : ℂ)) ξ = fxChar (d + p) (-(ξ * ↑a)) *
        fxDft d (fun x => (f (↑(a + 3 ^ p * x.val : ℕ)) : ℂ))
          (residueReduction (Nat.le_add_right d p) ξ) := by
    unfold fxDft
    rw [select_fiber_sum (a := a) (fun y => (f y : ℂ) * fxChar (d + p) (-(ξ * y)))
      (fun y hy => hs y fun e => hy (by rw [e, Complex.ofReal_zero, zero_mul])), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [select_fiber_phase, mul_left_comm]
  unfold errorAmp
  rw [he, norm_mul, norm_mul, norm_mul, fxChar_norm_eq_one, one_mul]
  simp only [norm_inv, norm_pow, Complex.norm_ofNat]
  rw [pow_add (3 : ℝ) d p]
  field_simp <;> ring

theorem select_fiber_amp_lift (f : ResidueGroup (d + p) → ℝ)
    (hs : ∀ y, f y ≠ 0 → residueReduction (Nat.le_add_left p d) y = ↑a)
    (ξ : ResidueGroup k) :
    errorAmp (fun x : ResidueGroup d => f (↑(a + 3 ^ p * x.val : ℕ)))
        (3 ^ (d - k) * (ξ.val : ResidueGroup d)) =
      3 ^ p * errorAmp f (3 ^ (d - k) * (ξ.val : ResidueGroup (d + p))) := by
  rw [← select_fiber_amp f hs, map_mul, map_pow, map_ofNat, residueReduction_natCast]

theorem select_dual_fourier {m n D : ℕ} (hmn : m ≤ n) (hn : n ≤ D)
    (F : ResidueGroup D → ℝ) {I : Finset ℕ} (G : ℕ → ResidueGroup n → ℝ)
    {z x b p a c : ℕ → ℝ} {L B : ℝ} (h : HeadDualData I z x b p a c L)
    (hb : L * 8.2 + ∑ i ∈ I, headDual (a i) (c i) ≤ B)
    (hx : ∀ i ∈ I, residueAvg n (fun y => G i y ^ 2) ≤ 0.751 * x i)
    (hF : ∀ t, m < t → t ≤ n → ∀ ξ : ResidueGroup t, IsUnit ξ →
      errorAmp F (3 ^ (D-t) * (ξ.val : ResidueGroup D)) ≤
        ∑ i ∈ I, z i * errorAmp (G i) (3 ^ (n-t) * (ξ.val : ResidueGroup n))) :
    residueAvg D (fun y => detail m n F y ^ 2) ≤ B ^ 2 :=
  h.square hb (error_triangle hmn hn F I G z (fun i => 0.751 * x i) h.amplitude hx hF)

end CollatzLocal.Narrow
end
