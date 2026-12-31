module

public import D37ForwardHead

/-! Weighted Parseval and the reciprocal price of the head-count window.
Only 36 integer comparisons independent of the conductor are needed. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward.Window

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {D m n H T i d W : ℕ}

private theorem split (H : ℕ) (J : Finset ℕ) (p q : ℕ → ℂ) :
    ‖∑ i ∈ J, p i * q i‖ ^ 2 ≤
      (∑ i ∈ J, ‖q i‖ ^ 2 / tax H i) * ∑ i ∈ J, tax H i * ‖p i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  let a (i : ℕ) := ‖q i‖ / √(tax H i)
  let b (i : ℕ) := √(tax H i) * ‖p i‖
  have he (i : ℕ) : ‖p i*q i‖ = a i * b i := by
    unfold a b
    rw [norm_mul,← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (tax_pos _ _)).ne',
      mul_comm]
  simp only [he]
  refine (sum_mul_sq_le_sq_mul_sq J a b).trans_eq ?_
  simp only [a,b,div_pow,mul_pow,Real.sq_sqrt (tax_pos _ _).le]

private theorem detail_bound (hmn : m ≤ n) (hn : n ≤ D) (f : ResidueGroup D → ℝ)
    (H : ℕ) (V : Finset BWord) (J : Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a, m < a → a ≤ n → ∀ ξ : ResidueGroup a, IsUnit ξ →
      ‖((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (f y : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D))‖ ^ 2 ≤
      K * ∑ d ∈ J, tax H d * ‖((2 : ℂ) ^ H)⁻¹ *
        ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))‖ ^ 2) :
    residueAvg D (fun y => detail m n f y ^ 2) ≤
      K * ∑ d ∈ J, tax H d * residueAvg n (fun y => headDensity n H V d y ^ 2) := by
  let g (d : ℕ) (y : ResidueGroup D) := headDensity n H V d (residueReduction hn y)
  have point (ω : ResidueGroup D) :
      ‖((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (detail m n f y : ℂ)) ω‖ ^ 2 ≤
        K * ∑ d ∈ J, tax H d * ‖((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (g d y : ℂ)) ω‖ ^ 2 := by
    rw [fxDft_detail hmn hn f ω]
    split
    · next h =>
      obtain ⟨a, hma, han, ξ, hξ, he⟩ := detail_frequency hmn hn h.1 h.2
      rw [he]
      simpa only [g, headDensity_fxDft_lift han hn H V] using hF a hma han ξ hξ
    · rw [mul_zero, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hK (sum_nonneg fun d _ => mul_nonneg (tax_pos H d).le (sq_nonneg _))
  rw [← normalized_fxDft_energy]
  refine (sum_le_sum fun ω _ => point ω).trans_eq ?_
  rw [← mul_sum, sum_comm]
  refine congrArg (K * ·) (sum_congr rfl fun d _ => ?_)
  rw [← mul_sum, normalized_fxDft_energy]
  apply congrArg (tax H d * ·)
  exact residueAvg_comp_residueReduction hn (fun y => headDensity n H V d y ^ 2)

theorem compare (hmn : m ≤ n) (hn : n ≤ D) (f : ResidueGroup D → ℝ)
    (H : ℕ) (V : Finset BWord) (J : Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a, m < a → a ≤ n → ∀ ξ : ResidueGroup a, IsUnit ξ → ∃ t : ℕ → ℂ,
      ((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (f y : ℂ))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
        (∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
          ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) * t d) ∧
      (∑ d ∈ J, ‖t d‖ ^ 2 / tax H d) ≤ K) :
    residueAvg D (fun y => detail m n f y ^ 2) ≤
      K * ∑ d ∈ J, tax H d * residueAvg n (fun y => headDensity n H V d y ^ 2) := by
  apply detail_bound hmn hn f H V J hK
  intro a hma han ξ hξ
  obtain ⟨t, he, ht⟩ := hF a hma han ξ hξ
  rw [he]
  exact (split H J (fun d => ((2 : ℂ) ^ H)⁻¹ *
    ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) t).trans
    (mul_le_mul_of_nonneg_right ht (sum_nonneg fun d _ => mul_nonneg (tax_pos H d).le (sq_nonneg _)))

private def quote (i : ℕ) :=
  16000000 * (104^5 + (103-i)^5) / ((16+i^2)*(103-i)^5) + 1

private def tally : ℕ → ℕ
  | 0 => 0
  | i+1 => tally i + quote i

private theorem tally_sum (n : ℕ) : (∑ i ∈ range n, quote i) = tally n := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [sum_range_succ,ih,tally]

private noncomputable def left (i : ℕ) : ℝ := 16 / (16 + (i:ℝ)^2)
private noncomputable def right (i : ℕ) : ℝ := left i * (104 / ((103-i:ℕ):ℝ))^5

private theorem reserve (hi : i < 36) :
    left i + right i ≤ (quote i:ℝ) / 1000000 := by
  have h : ∀ k < 36, 16000000 * (104^5+(103-k)^5) ≤ quote k * ((16+k^2)*(103-k)^5) :=
    by decide +kernel
  have hc : (16000000:ℝ)*(104^5+((103-i:ℕ):ℝ)^5) ≤
      quote i * ((16+(i:ℝ)^2)*((103-i:ℕ):ℝ)^5) := by exact_mod_cast h i hi
  have hp : (0:ℝ) < ((103-i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  unfold right left
  field_simp
  linarith only [hc]

private theorem sum_bound :
    (∑ i ∈ range 36, (left i + right i)) ≤ (16.2:ℝ) := by
  refine (sum_le_sum fun i hi => reserve (mem_range.mp hi)).trans ?_
  rw [← sum_div,← Nat.cast_sum,tally_sum,show tally 36 = 16067538 by decide +kernel]
  norm_num

def mid (H : ℕ) := H/2+30
def center (m H : ℕ) := m+1-mid H

private theorem tax_lower (hh : 0 < H) (hp : 2*mid H = H+60) (hw : H ≤ 64*T^2)
    (hd : mid H + i*T ≤ d ∨ d+i*T ≤ mid H) :
    1 / tax H d ≤ left i := by
  have ha : (H:ℝ) ≤ 64*(T:ℝ)^2 := by exact_mod_cast hw
  have hb : (2:ℝ)*i*T ≤ 2*(d:ℝ)-H-60 ∨ (2:ℝ)*i*T ≤ -(2*(d:ℝ)-H-60) := by
    have he : (2:ℝ)*mid H = H+60 := by exact_mod_cast hp
    rcases hd with h|h
    · have hf : (mid H:ℝ)+i*T ≤ d := by exact_mod_cast h
      left
      linarith only [he,hf]
    have hf : (d:ℝ)+i*T ≤ mid H := by exact_mod_cast h
    right
    linarith only [he,hf]
  have hc : (2*(i:ℝ)*T)^2 ≤ (2*(d:ℝ)-H-60)^2 := by
    rcases hb with h|h
    · exact pow_le_pow_left₀ (by positivity) h 2
    exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (neg_sq _)
  have hd' : 16+ (i:ℝ)^2 ≤ 16*tax H d := by
    rw [tax,mul_add,mul_one, ← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀
      (Nat.cast_pos.mpr hh)]
    linarith only [hc,mul_le_mul_of_nonneg_left ha (sq_nonneg (i:ℝ))]
  rw [left,div_le_div_iff₀ (tax_pos _ _) (by positivity),one_mul]
  exact hd'

noncomputable def unit (m H d : ℕ) : ℝ :=
  (1 / ((m+1-d:ℕ):ℝ)^5) / tax H d

private theorem interval {z : ℕ} (ht : 0 < T) (hs : 104*T ≤ center m H)
    (hz : 0 < z) (hd : z*center m H ≤ 104*(m+1-d)) :
    1/((m+1-d:ℕ):ℝ)^5 ≤ (104 / (z:ℝ))^5 / ((center m H : ℝ)^5) := by
  have hm : 0 < center m H := by omega
  have hv : 0 < m+1-d := by have := Nat.mul_pos hz hm; omega
  have hd' : (z:ℝ)*center m H ≤ 104*((m+1-d:ℕ):ℝ) := by exact_mod_cast hd
  rw [← one_pow 5,← div_pow,← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  field_simp
  linarith only [hd']

private theorem point (hh : 0 < H) (hp : 2*mid H = H+60) (hw : H ≤ 64*T^2)
    (ht : 0 < T) (hs : 104*T ≤ center m H) (hi : i < 36) :
    (d < mid H → (mid H-d)/T=i → unit m H d ≤ left i / (center m H:ℝ)^5) ∧
    (mid H ≤ d → (d-mid H)/T=i → unit m H d ≤ right i / (center m H:ℝ)^5) := by
  have hr : 0 < center m H := by omega
  have he : m+1 = center m H+mid H := by unfold center at *; omega
  constructor
  · intro hd he'
    have hl : i*T ≤ mid H-d := by rw [← he']; exact Nat.div_mul_le_self _ _
    have h₁ := tax_lower (i := i) (d := d) hh hp hw (Or.inr (by omega))
    have h₂ := interval (z := 104) (d := d) ht hs (by decide) (by omega)
    rw [show 104 / ((104:ℕ):ℝ) = 1 by norm_num,one_pow] at h₂
    rw [unit,div_eq_mul_inv _ (tax H d),← one_div (tax H d)]
    refine (mul_le_mul h₂ h₁ (div_nonneg zero_le_one (tax_pos _ _).le) (by positivity)).trans_eq ?_
    ring
  intro hd he'
  have hl : i*T ≤ d-mid H := by rw [← he']; exact Nat.div_mul_le_self _ _
  have hk : d-mid H < (i+1)*T := (Nat.div_lt_iff_lt_mul ht).mp (by omega)
  have h₁ := tax_lower (i := i) (d := d) hh hp hw (Or.inl (by omega))
  have h₂ := interval (z := 103-i) (d := d) ht hs (by omega) (by
    rw [Nat.sub_mul 103]
    have hc := Nat.mul_le_mul_left i hs
    rw [Nat.add_mul] at hk
    rw [Nat.mul_left_comm] at hc
    omega)
  rw [unit,div_eq_mul_inv _ (tax H d),← one_div (tax H d)]
  refine (mul_le_mul h₂ h₁ (div_nonneg zero_le_one (tax_pos _ _).le) (by positivity)).trans_eq ?_
  rw [right]
  ring


private theorem row_bound {V : Finset ℕ} {f : ℕ → ℕ} {c : ℝ}
    (hcard : (V.filter (fun d => f d = i)).card ≤ T)
    (hc : 0 ≤ c)
    (h : ∀ d ∈ V, f d = i → unit m H d ≤ c) :
    ∑ d ∈ V with f d = i, unit m H d ≤ (T:ℝ)*c := by
  refine le_trans (sum_le_sum fun d hd => h d (mem_filter.mp hd).1 (mem_filter.mp hd).2) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hc

theorem integrated (hh : 0 < H) (hp : 2*mid H = H+60) (hw : H ≤ 64*T^2)
    (ht : 0 < T) (hs : 104*T ≤ center m H) (hr : W+30 < 36*T) :
    ∑ d ∈ Icc (winLo H W) (winHi H W), unit m H d ≤
      16.2 * (T:ℝ) / (center m H:ℝ)^5 := by
  let J := Icc (winLo H W) (winHi H W)
  let L := J.filter (fun d => d < mid H)
  let U := J.filter (fun d => ¬ d < mid H)
  let l (d : ℕ) := (mid H-d)/T
  let r (d : ℕ) := (d-mid H)/T
  have jl (d : ℕ) (hd : d ∈ L) : l d ∈ range 36 := by
    have h := (mem_Icc.mp (mem_filter.mp hd).1).1
    unfold winLo at h
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr (by omega))
  have jr (d : ℕ) (hd : d ∈ U) : r d ∈ range 36 := by
    have h := (mem_Icc.mp (mem_filter.mp hd).1).2
    unfold winHi at h
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr (by omega))
  have sl (i : ℕ) : (L.filter (fun d => l d = i)).card ≤ T := by
    have hsub : L.filter (fun d => l d = i) ⊆ Ico (mid H+1-(i+1)*T) (mid H+1-i*T) := by
      intro d hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      have hd' := (mem_filter.mp hd).2
      unfold l at he
      have h₁ : i*T ≤ mid H-d := by rw [← he]; exact Nat.div_mul_le_self _ _
      have h₂ : mid H-d < (i+1)*T := (Nat.div_lt_iff_lt_mul ht).mp (by omega)
      exact mem_Ico.mpr (by omega)
    exact (card_le_card hsub).trans (by rw [Nat.card_Ico,Nat.add_mul,one_mul]; omega)
  have sr (i : ℕ) : (U.filter (fun d => r d = i)).card ≤ T := by
    have hsub : U.filter (fun d => r d = i) ⊆ Ico (mid H+i*T) (mid H+(i+1)*T) := by
      intro d hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      have hd' := (mem_filter.mp hd).2
      unfold r at he
      have h₁ : i*T ≤ d-mid H := by rw [← he]; exact Nat.div_mul_le_self _ _
      have h₂ : d-mid H < (i+1)*T := (Nat.div_lt_iff_lt_mul ht).mp (by omega)
      exact mem_Ico.mpr (by omega)
    exact (card_le_card hsub).trans (by rw [Nat.card_Ico,Nat.add_mul,one_mul]; omega)
  rw [← sum_filter_add_sum_filter_not J (fun d => d < mid H),
    ← sum_fiberwise_of_maps_to jl,← sum_fiberwise_of_maps_to jr,← sum_add_distrib]
  have hu := mul_le_mul_of_nonneg_left sum_bound (Nat.cast_nonneg T (α := ℝ))
  have hv := div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (center m H:ℝ)^5)
  rw [mul_comm (16.2:ℝ)]
  refine le_trans ?_ hv
  rw [mul_sum,sum_div]
  refine sum_le_sum fun i hi => ?_
  have he (d : ℕ) := point (d := d) hh hp hw ht hs (mem_range.mp hi)
  have h₁ := row_bound (m := m) (H := H) (sl i)
    (by unfold left; positivity : 0 ≤ left i / (center m H:ℝ)^5)
    (fun d hd => (he d).1 (mem_filter.mp hd).2)
  have h₂ := row_bound (m := m) (H := H) (sr i)
    (by unfold right left; positivity : 0 ≤ right i / (center m H:ℝ)^5)
    (fun d hd => (he d).2 (not_lt.mp (mem_filter.mp hd).2))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

#print axioms compare
#print axioms integrated

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward.Window
end