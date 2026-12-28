module

public import D37ClipLite
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip

open Finset Real

open Gauss

def ExpandedAt (R : ℕ → ℕ → Prop) (k m : ℕ) (d : ℝ) (i j : ℕ) :=
  Expands (shift d) (range (2^m)) (fun x y => R (pack k (i,x)) (pack k (j,y)))

theorem ExpandedAt.lower {R : ℕ → ℕ → Prop} {k m i j : ℕ} {a b : ℝ}
    (h : ExpandedAt R k m a i j) (he : b ≤ a) : ExpandedAt R k m b i j :=
  Expands.weaken h ⟨0,mem_range.mpr (by positivity)⟩ (fun p _ => shift_le he p)

private theorem liftDigit {R : ℕ → ℕ → Prop} {k m r : ℕ} {t s : ℝ}
    {c : ℕ → ℕ → ℝ} (ht : 0 < t) (hc : DigitBound (range (2^k)) c (s/t))
    (h : ∀ i < 2^k, ∀ j < 2^k,
      ExpandedAt R k m ((r:ℝ)/1000*t - c i j) i j) :
    Expands (shift ((r:ℝ)/1000*s)) (range (2^(k+m))) R := by
  let H (i j x y : ℕ) := R (pack k (i,x)) (pack k (j,y))
  have hz := hc.product (T := range (2^m)) (H := H) ⟨0,mem_range.mpr (by positivity)⟩
    (d := (r:ℝ)/1000*t) (by positivity)
    (fun i hi j hj => h i (mem_range.mp hi) j (mem_range.mp hj))
  rw [show s/t*((r:ℝ)/1000*t) = (r:ℝ)/1000*s by field_simp] at hz
  exact hz.transport _ _ (pack_bij k m) (pack_bij k m) fun _ _ _ _ e => e

private theorem scaled {r a c : ℕ} {t : ℝ} (ht : 0 < t) (h : r ≤ a+c) :
    (r:ℝ)/1000*t - (c:ℝ)/1000*t ≤ (a:ℝ)/1000*t := by
  have hh : (r:ℝ) ≤ (a:ℝ)+c := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right hh ht.le]

theorem liftTwo (hvar : FourVariance)
    {R : ℕ → ℕ → Prop} {m u v a b r : ℕ} {t s : ℝ}
    (hu : Odd u) (hv : Odd v) (hop : u%4 ≠ v%4)
    (hab : b ≤ a) (hr : r ≤ b + bonus (a-b))
    (ht : 0 < t) (hs : 0 < s) (h : s^2 ≤ t^2*(1-t^2/2))
    (stay : ∀ i < 4, ExpandedAt R 2 m ((r:ℝ)/1000*t) i i)
    (easy : ∀ i < 4, ∀ j < 4, j ≡ i+u [MOD 4] ∨ j ≡ i+2*u [MOD 4] →
      ExpandedAt R 2 m ((a:ℝ)/1000*t) i j)
    (cost : ∀ i < 4, ∀ j < 4, j ≡ i+v [MOD 4] →
      ExpandedAt R 2 m ((b:ℝ)/1000*t) i j) :
    Expands (shift ((r:ℝ)/1000*s)) (range (2^(2+m))) R := by
  have hh : (s/t)^2 ≤ 1-t^2/2 := by
    rw [div_pow,div_le_iff₀ (pow_pos ht _),mul_comm (1-t^2/2)]
    exact h
  apply liftDigit (k := 2) (m := m) ht (fourBound hvar (a-b) v ht (div_pos hs ht) hh)
  intro i hi j hj
  rcases fourOptions (d := a-b) (t := t) hu hv hop hi hj with
    ⟨he,hc⟩ | ⟨he,hc⟩ | ⟨he,hc⟩
  · subst j
    rw [hc,sub_zero]
    exact stay i hi
  · rw [hc]
    exact (easy i hi j hj he).lower (scaled ht (cost_budget hab hr))
  · rw [hc]
    exact (cost i hi j hj he).lower (scaled ht hr)

private def oneCost (t : ℝ) (i j : ℕ) := if i = j then (0:ℝ) else t

private theorem oneBound {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (h : s^2 ≤ t^2*(1-t^2/4)) : DigitBound (range 2) (oneCost t) (s/t) := by
  have hh : (s/t)^2 ≤ 1-t^2/4 := by
    rw [div_pow,div_le_iff₀ (pow_pos ht _),mul_comm (1-t^2/4)]
    exact h
  refine DigitBound.of_range (D := t) ⟨0,by decide⟩ (div_pos hs ht) ?_ ?_ ?_ ?_
  · intro i _
    simp [oneCost]
  · intro i _ j _ k _
    by_cases he : i = j
    · simp [oneCost,he]
    by_cases hf : j = k
    · simp [oneCost,hf]
    simp only [oneCost,ite_eq_right he,ite_eq_right hf]
    split <;> linarith only [ht]
  · intro i _ j _
    unfold oneCost
    split <;> linarith only [ht]
  · linarith only [hh]

theorem liftOne {R : ℕ → ℕ → Prop} {m u a r : ℕ} {t s : ℝ}
    (hu : Odd u) (hr : r ≤ a+1000)
    (ht : 0 < t) (hs : 0 < s) (h : s^2 ≤ t^2*(1-t^2/4))
    (stay : ∀ i < 2, ExpandedAt R 1 m ((r:ℝ)/1000*t) i i)
    (mark : ∀ i < 2, ∀ j < 2, j ≡ i+u [MOD 2] →
      ExpandedAt R 1 m ((a:ℝ)/1000*t) i j) :
    Expands (shift ((r:ℝ)/1000*s)) (range (2^(1+m))) R := by
  apply liftDigit (k := 1) (m := m) ht (oneBound ht hs h)
  intro i hi j hj
  by_cases he : i = j
  · subst j
    rw [oneCost,ite_eq_left (rfl : i = i),sub_zero]
    exact stay i hi
  have hu' : j ≡ i+u [MOD 2] := by
    obtain ⟨n,rfl⟩ := hu
    unfold Nat.ModEq
    omega
  rw [oneCost,ite_eq_right he]
  apply (mark i hi j hj hu').lower
  have h₁ : (r:ℝ) ≤ (a:ℝ)+1000 := by exact_mod_cast hr
  linarith only [mul_le_mul_of_nonneg_right h₁ ht.le]

#print axioms liftOne
#print axioms liftTwo

end CollatzLocal.Narrow.DensityRoute.Port.Clip
end
end
