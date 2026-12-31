module
public import D37DeltaOctCore
public import D37DeltaOctRepair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cost-three to cost-two comparison of Gaussian mixtures.
There is at most one input that needs lowering. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
open Gauss Finset

set_option maxHeartbeats 1800000

theorem three {i p q : ℕ} (hi : i < 8) (hp : p < 8) (hq : q < 8)
    (hip : i ≠ p) (hiq : i ≠ q) (hpq : p ≠ q)
    {u v : ℕ → ℝ} (h : ∀ k < 8, k ≠ i → u k ≤ v k)
    (h' : u i + u p + u q ≤ v i + v p + v q) :
    (∑ k ∈ range 8, u k) ≤ ∑ k ∈ range 8, v k := by
  have sub : ({i,p,q} : Finset ℕ) ⊆ range 8 := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rw [mem_range]
    omega
  rw [← sum_sdiff sub (f:=u),← sum_sdiff sub (f:=v)]
  refine add_le_add (sum_le_sum ?_) ?_
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hk
    exact h k (mem_range.mp h₁) fun e => h₂ (by simp [e])
  simpa [hip,hiq,hpq,add_assoc] using h'

theorem close {u v : ℕ → ℝ} {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hda : d*a ≤ 2/3)
    (h : ∀ k < 8, ∀ l < 8, u k - v l ≤ (cost (delta k l) : ℝ)*a) :
    ∃ w : ℕ → ℝ,
      (∀ i < 8, ∀ j < 8, w i - w j ≤ (small (delta i j) : ℝ)*a) ∧
      (∑ i ∈ range 8, cdf (u i)) ≤ (∑ i ∈ range 8, cdf (w i)) ∧
      (∑ i ∈ range 8, cdf (w i + d)) ≤ (∑ i ∈ range 8, cdf (v i + d)) := by
  by_cases he : ∃ i < 8, ∃ j < 8, delta i j = 3 ∧ v j < u i - 2*a
  case neg =>
    have hc (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) :
        u i - v j ≤ (small (delta i j) : ℝ)*a := by
      by_cases e : delta i j = 3
      · have he' : u i - 2*a ≤ v j := le_of_not_gt fun e' => he ⟨i,hi,j,hj,e,e'⟩
        rw [e,show small 3 = 2 by decide]
        push_cast
        linarith only [he']
      simpa only [cost,ite_eq_right e] using h i hi j hj
    obtain ⟨w,hw,hv,hc⟩ := both ha.le hc
    exact ⟨w,hc,sum_le_sum fun i hi => cdf_strict.monotone (hw i (mem_range.mp hi)),
      sum_le_sum fun i hi => cdf_strict.monotone (add_le_add_left (hv i (mem_range.mp hi)) d)⟩
  obtain ⟨i,hi,j,hj,hij,hb⟩ := he
  obtain ⟨p,hp,q,hq,ip,iq,jp,jq,pq,e₁,e₂,e₃,e₄⟩ := ends i hi j hj hij
  have h' := h i hi j hj
  rw [hij,show cost 3 = 3 by decide] at h'
  push_cast at h'
  obtain ⟨t,ht,hl,hr⟩ := repair ha hd hda hb (by linarith only [h'])
  obtain ⟨w,hu,hv,hw,hw',hc⟩ := adjust ha.le h hi hj hij hb ht
  have inter (k : ℕ) (hk : k < 8) (e : delta i k = 1 ∨ delta i k = 2)
      (f : delta k j = 1 ∨ delta k j = 2) :
      u k ≤ v j + a ∧ u i - 2*a + (d+a) ≤ v k + d ∧ w k = t+a := by
    have h₁ : cost (delta i k) = 1 ∧ small (delta i k) = 1 := by
      rcases e with e|e <;> rw [e] <;> decide
    have h₂ : cost (delta k j) = 1 ∧ small (delta k j) = 1 := by
      rcases f with f|f <;> rw [f] <;> decide
    have a₁ := h i hi k hk
    have a₂ := h k hk j hj
    have b₁ := hc i hi k hk
    have b₂ := hc k hk j hj
    simp only [h₁.1,h₂.1,h₁.2,h₂.2,Nat.cast_one,one_mul] at a₁ a₂ b₁ b₂
    exact ⟨by linarith only [a₂],by linarith only [a₁],by linarith only [b₁,b₂,hw,hw']⟩
  obtain ⟨p₁,p₂,p₃⟩ := inter p hp (.inl e₁) (.inr e₂)
  obtain ⟨q₁,q₂,q₃⟩ := inter q hq (.inr e₃) (.inl e₄)
  refine ⟨w,hc,?_,?_⟩
  · refine three hi hp hq ip iq pq (fun k hk ne => cdf_strict.monotone (hu k hk ne)) ?_
    rw [p₃,q₃]
    rw [sub_add_cancel] at hl
    linarith only [hl,cdf_strict.monotone p₁,cdf_strict.monotone q₁,cdf_strict.monotone hw]
  refine three hj hp hq jp jq pq (fun k hk ne =>
    cdf_strict.monotone (add_le_add_left (hv k hk ne) d)) ?_
  rw [p₃,q₃,show t+a+d=t+(d+a) by ring]
  linarith only [hr,cdf_strict.monotone p₂,cdf_strict.monotone q₂,
    cdf_strict.monotone (add_le_add_left hw' d)]

#print axioms close
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
