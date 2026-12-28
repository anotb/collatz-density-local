module

public import D37ClipBase

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip

open Finset Real

def bonus (d : ℕ) := min 1850 (1414 + 66*d/100)

def easy (d : ℕ) := max 1000 (bonus d - d)

def fourCost (d q : ℕ) (t : ℝ) (i j : ℕ) : ℝ :=
  if i = j then 0 else if (i+q)%4 = j then (bonus d:ℝ)/1000*t else (easy d:ℝ)/1000*t

def FourVariance : Prop :=
  ∀ {ι : Type} {S : Finset ι} {z : ι → ℝ} {a b t s : ℝ},
    S.card = 4 → 0 < t → s^2 ≤ 1 - t^2/2 →
    a ≤ b → b ≤ 1850/1000 → 33*a + 17*b ≤ 707/10 →
    (∀ i ∈ S, ∀ j ∈ S, z i - z j ≤ b*t) →
    (∀ i ∈ S, ∀ j ∈ S, a*t < z i - z j →
      ∀ k ∈ S, k ≠ i → k ≠ j → z i - z k ≤ a*t ∧ z k - z j ≤ a*t) →
    Gauss.VarianceBound S z s

theorem cost_caps (d : ℕ) :
    1000 ≤ easy d ∧ easy d ≤ bonus d ∧ bonus d ≤ 1850 ∧
    33 * easy d + 17 * bonus d ≤ 70700 := by
  unfold easy bonus
  omega

theorem cost_budget {x y r : ℕ} (hxy : x ≤ y)
    (hr : r ≤ x + bonus (y-x)) :
    r ≤ y + easy (y-x) := by
  unfold easy
  omega

theorem fourOptions {u v i j d : ℕ} {t : ℝ} (hu : Odd u) (hv : Odd v)
    (hop : u%4 ≠ v%4) (hi : i<4) (hj : j<4) :
    (j=i ∧ fourCost d v t i j = 0) ∨
    ((j ≡ i+u [MOD 4] ∨ j ≡ i+2*u [MOD 4]) ∧ fourCost d v t i j = (easy d:ℝ)/1000*t) ∨
    (j ≡ i+v [MOD 4] ∧ fourCost d v t i j = (bonus d:ℝ)/1000*t) := by
  by_cases h : i = j
  · exact Or.inl ⟨h.symm,by simp [fourCost,h]⟩
  by_cases hv' : (i+v)%4 = j
  · exact Or.inr (Or.inr ⟨show j%4 = (i+v)%4 by rw [hv',Nat.mod_eq_of_lt hj],
      by simp [fourCost,h,hv']⟩)
  refine Or.inr (Or.inl ⟨?_,by simp [fourCost,h,hv']⟩)
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  unfold Nat.ModEq
  omega

theorem four_laws (d q : ℕ) {t : ℝ} (ht : 0 < t) :
    (∀ i j, fourCost d q t i j ≤ (bonus d:ℝ)/1000*t) ∧
    (∀ i j, i ≠ j → (easy d:ℝ)/1000*t ≤ fourCost d q t i j) ∧
    (∀ i j, (easy d:ℝ)/1000*t < fourCost d q t i j → (i+q)%4 = j) := by
  obtain ⟨_,h,_,_⟩ := cost_caps d
  have he : (easy d:ℝ)/1000*t ≤ (bonus d:ℝ)/1000*t :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) ht.le
  constructor
  · intro i j
    unfold fourCost
    split
    · positivity
    · split
      · exact le_rfl
      · exact he
  refine ⟨?_,?_⟩
  · intro i j hij
    rw [fourCost,ite_eq_right hij]
    split
    · exact he
    · exact le_rfl
  intro i j hlt
  by_contra hn
  rw [fourCost,ite_eq_right hn] at hlt
  split at hlt
  · exact hlt.not_ge (by positivity)
  · exact lt_irrefl _ hlt

theorem fourBound (hvar : FourVariance) (d q : ℕ) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hv : s^2 ≤ 1 - t^2/2) :
    Gauss.DigitBound (range 4) (fourCost d q t) s := by
  obtain ⟨hmin,hab,hmax,hline⟩ := cost_caps d
  obtain ⟨hupper,hlower,hexp⟩ := four_laws d q ht
  have hb : (bonus d:ℝ) ≤ 1850 := by exact_mod_cast hmax
  have ha : (1000:ℝ) ≤ easy d := by exact_mod_cast hmin
  refine ⟨⟨0,by decide⟩,hs,fun i _ => by simp [fourCost],?_,?_⟩
  · intro i _ j _ k _
    by_cases hij : i = j
    · subst j
      simp [fourCost]
    by_cases hjk : j = k
    · subst k
      simp [fourCost]
    apply (hupper i k).trans
    apply le_trans _ (add_le_add (hlower i j hij) (hlower j k hjk))
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ ht.le
    linarith only [hb,ha]
  intro z hz
  apply hvar (a := (easy d:ℝ)/1000) (b := (bonus d:ℝ)/1000)
      (by rw [card_range]) ht hv
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
  · exact div_le_div_of_nonneg_right hb (by positivity)
  · have hh : (33:ℝ)*easy d + 17*bonus d ≤ 70700 := by exact_mod_cast hline
    linarith only [hh]
  · exact fun i hi j hj => (hz i hi j hj).trans (hupper i j)
  intro i hi j hj hlt k hk hki hkj
  have he := hexp i j (hlt.trans_le (hz i hi j hj))
  constructor
  · by_contra! hn
    exact hkj ((hexp i k (hn.trans_le (hz i hi k hk))).symm.trans he)
  · by_contra! hn
    have he' := hexp k j (hn.trans_le (hz k hk j hj))
    have hm : k+q ≡ i+q [MOD 4] := he'.trans he.symm
    exact hki ((hm.add_right_cancel' q).eq_of_lt_of_lt (mem_range.mp hk) (mem_range.mp hi))

#print axioms cost_caps
#print axioms fourOptions
#print axioms fourBound

end CollatzLocal.Narrow.DensityRoute.Port.Clip
end
end
