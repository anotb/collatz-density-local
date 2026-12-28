module
public import Level.Five.GateNarrowErrorTriangle

/-! A column may pay for a group of counts tested at the same frequency.
Different columns can overlap. Singletons give the scalar triangle bound. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

structure Columns where
  counts : Finset ℕ
  groups : Finset ℕ
  c : ℕ → ℕ → ℝ
  pos : ∀ b ∈ groups, ∀ i ∈ counts, 0 ≤ c b i

namespace Columns

def relay (P : Columns) (x : ℕ → ℝ) :=
  ∑ b ∈ P.groups, √(∑ i ∈ P.counts, P.c b i * x i ^ 2)
def toll (P : Columns) (E : ℕ → ℝ) :=
  (∑ b ∈ P.groups, √(∑ i ∈ P.counts, P.c b i * E i))^2

theorem relay_nonneg (P : Columns) (x : ℕ → ℝ) : 0 ≤ P.relay x :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem toll_scale (P : Columns) (E : ℕ → ℝ) {T : ℝ} (h : 0 ≤ T) :
    P.toll (fun i => T * E i) = T * P.toll E := by
  have he (b : ℕ) : (∑ i ∈ P.counts, P.c b i * (T*E i)) =
      T*(∑ i ∈ P.counts, P.c b i*E i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm ..
  simp only [toll,he,Real.sqrt_mul h,← mul_sum,mul_pow,Real.sq_sqrt h]

theorem aggregate {κ : Type*} (P : Columns) (W : Finset κ) (a : κ → ℝ)
    (X : ℕ → κ → ℝ) (E : ℕ → ℝ)
    (hpos : ∀ w ∈ W, 0 ≤ a w) (ha : ∀ w ∈ W, a w ≤ P.relay (fun i => X i w))
    (hx : ∀ i ∈ P.counts, (∑ w ∈ W, X i w^2) ≤ E i) :
    (∑ w ∈ W, a w^2) ≤ P.toll E := by
  let F b w := √(∑ i ∈ P.counts, P.c b i * X i w^2)
  let e b := ∑ i ∈ P.counts, P.c b i * E i
  have hc (b : ℕ) (hb : b ∈ P.groups) : (∑ w ∈ W, F b w^2) ≤ e b := by
    have hh (w : κ) : F b w^2 = ∑ i ∈ P.counts, P.c b i * X i w^2 :=
      Real.sq_sqrt (sum_nonneg fun i hi => mul_nonneg (P.pos b hb i hi) (sq_nonneg _))
    simp only [hh]
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hx i hi) (P.pos b hb i hi)
  have h := error_matrix W P.groups a F (fun _ => 1) e hpos
    (fun _ _ => zero_le_one) (by simpa only [one_mul,relay,F] using ha) hc
  simpa only [one_mul,toll,e] using h

variable {m n D : ℕ}

def Peaks (P : Columns) (m n : ℕ) (F : ResidueGroup D → ℝ)
    (G : ℕ → ResidueGroup n → ℝ) : Prop :=
  ∀ a, m < a → a ≤ n → ∀ ξ : ResidueGroup a, IsUnit ξ →
    errorAmp F (3^(D-a)*(ξ.val:ResidueGroup D)) ≤
    P.relay (fun i => errorAmp (G i) (3^(n-a)*(ξ.val:ResidueGroup n)))

theorem fourier (P : Columns) (hm : m ≤ n) (hn : n ≤ D)
    (F : ResidueGroup D → ℝ) (G : ℕ → ResidueGroup n → ℝ)
    (E : ℕ → ℝ) (hp : P.Peaks m n F G)
    (he : ∀ i ∈ P.counts, residueAvg n (fun x => G i x^2) ≤ E i) :
    residueAvg D (fun x => detail m n F x ^ 2) ≤ P.toll E := by
  let g (i : ℕ) (y : ResidueGroup D) := G i (residueReduction hn y)
  have eq {a : ℕ} (ha : a ≤ n) (ξ : ResidueGroup a) (i : ℕ) :
      errorAmp (g i) (3^(D-a)*(ξ.val:ResidueGroup D)) =
      errorAmp (G i) (3^(n-a)*(ξ.val:ResidueGroup n)) := by
    have h := fxDft_lift_pair ha (le_refl n) (fun y => (G i y:ℂ)) ξ
    simp only [residueReduction_self] at h
    rw [errorAmp,errorAmp,fxDft_lift_pair ha hn (fun y => (G i y:ℂ)) ξ,h]
  rw [← normalized_fxDft_energy]
  refine P.aggregate univ (errorAmp (detail m n F)) (fun i => errorAmp (g i)) E
    (fun _ _ => norm_nonneg _) ?_ ?_
  · intro ω _
    by_cases h : (3:ResidueGroup D)^m*ω ≠ 0 ∧ (3:ResidueGroup D)^n*ω = 0
    · obtain ⟨a,hma,ha,ξ,hξ,rfl⟩ := detail_frequency hm hn h.1 h.2
      have ht := hp a hma ha ξ hξ
      simp only [← eq ha ξ] at ht
      unfold errorAmp
      rw [fxDft_detail hm hn F,ite_eq_left h]
      exact ht
    unfold errorAmp
    rw [fxDft_detail hm hn F,ite_eq_right h,mul_zero,norm_zero]
    exact P.relay_nonneg _
  intro i hi
  unfold errorAmp
  rw [normalized_fxDft_energy]
  exact (residueAvg_comp_residueReduction hn (fun y => G i y ^ 2)).trans_le (he i hi)

#print axioms aggregate
#print axioms toll_scale
#print axioms fourier
end Columns
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
