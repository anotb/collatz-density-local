module
public import D37NoiseEnvelope

/-! A diagonal norm test eliminates the quantifier over real vectors.
The zero-price convention is essential at the late dates. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def Dual (I : Finset ℕ) (w f : ℕ → ℝ) : Prop :=
  (∀ i ∈ I, w i = 0 → f i = 0) ∧ (∑ i ∈ I, (f i)^2 / w i) ≤ 1

theorem dual_iff (I : Finset ℕ) (w f : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i) :
    Dual I w f ↔
    ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) → (∑ i ∈ I, f i * x i)^2 ≤ ∑ i ∈ I, w i * (x i)^2 := by
  constructor
  · rintro ⟨hz,hp⟩ x _
    let a (i : ℕ) := f i / √(w i)
    let b (i : ℕ) := √(w i) * x i
    have he (i : ℕ) (hi : i ∈ I) : f i * x i = a i * b i := by
      unfold a b
      by_cases h : w i = 0
      · rw [hz i hi h,zero_div,zero_mul,zero_mul]
      have hn : √(w i) ≠ 0 := (Real.sqrt_pos_of_pos (lt_of_le_of_ne (hw i) (Ne.symm h))).ne'
      rw [← mul_assoc,div_mul_cancel₀ _ hn]
    rw [sum_congr rfl he]
    refine (sum_mul_sq_le_sq_mul_sq I a b).trans ?_
    simp only [a,b,div_pow,mul_pow,Real.sq_sqrt (hw _)]
    exact mul_le_of_le_one_left (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) hp
  intro h
  constructor
  · intro i hi h0
    have hh := h (fun j => if j=i then 1 else 0) (fun _ => by split <;> norm_num)
    rw [sum_eq_single_of_mem i hi,sum_eq_single_of_mem i hi,h0,zero_mul,ite_eq_left rfl,mul_one] at hh
    · exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
    · intro j _ hj
      simp [hj]
    intro j _ hj
    simp [hj]
  have ht := h (fun i => f i/w i) (fun i => div_nonneg (hf i) (hw i))
  have hu (i : ℕ) : w i * (f i/w i)^2 = (f i)^2/w i := by
    by_cases h0 : w i = 0
    · simp [h0]
    field_simp
  have hv (i : ℕ) : f i*(f i/w i) = (f i)^2/w i := by rw [← mul_div_assoc,sq]
  simp only [hu,hv] at ht
  nlinarith only [ht,sq_nonneg ((∑ i ∈ I, (f i)^2/w i)-1)]

theorem zero_wave {a H i : ℕ} (hH : H ≤ 2665) (hi : i+1461 < H) (ξ : ResidueGroup a) :
    wave H ξ i = 0 := by
  have h : ∀ k, (Calendar.first k).date ≤ (Calendar.first k).low+1461 := by decide +kernel
  have he (k : Fin 8) : endings H i k = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨hv,hv',_⟩ := mem_filter.mp hv
    have ht := (first_range k).1
    have hr := h k
    have ho : ones v ≤ v.length := List.count_le_length
    rw [mem_allWords] at hv
    omega
  unfold wave
  rw [sum_eq_zero,mul_zero]
  intro k _
  simp [afterHead,lastLaw,he,refHead,headLaw,lawFT,fxDft]

theorem diagonal_nonneg (r : ℕ) (l : Line) (i : ℕ) : 0 ≤ diagonal r l i :=
  by unfold diagonal slope; positivity

def UnitTest (r : ℕ) (l : Line) : Prop :=
  ∀ a, mesh r < a → a ≤ mesh (r+1) → ∀ ξ : ResidueGroup a, IsUnit ξ →
    Dual (range 1392) (diagonal (r+1) l) (fun i => ‖wave (616+stop (r+1)) ξ i‖)

theorem unit_iff (r : ℕ) (l : Line) : UnitTest r l ↔ ClockTest r l := by
  unfold UnitTest ClockTest
  simp only [dual_iff _ _ (fun i => ‖wave _ _ i‖) (diagonal_nonneg _ _) (fun _ => norm_nonneg _)]

#print axioms dual_iff
#print axioms zero_wave
#print axioms unit_iff
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
