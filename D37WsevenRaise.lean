module

public import D37WsevenFields

/-! The same extra amount at each of the eight initial calendar tests.
The lift of the arithmetic threshold is measured in units of 1/10000. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar.Raised
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option exponentiation.threshold 25000

def Pass (u z : ℕ) : Prop :=
  ∃ (k : Fin 8) (ξ : ℝ) (A : Finset BWord), Eligible (first k) ξ A ∧
    ((quote k : ℝ) + u) / 10000 ≤ initial A z

theorem pass_of_mean {u z : ℕ} {ξ : ℝ} {A : Fin 8 → Finset BWord}
    (he : ∀ k, Eligible (first k) ξ (A k))
    (h : (101611 + (u : ℝ)) / 10000 ≤ (∑ k, initial (A k) z) / 8) : Pass u z := by
  by_contra hn
  have hs (k : Fin 8) (_ : k ∈ (univ : Finset (Fin 8))) :
      initial (A k) z < ((quote k : ℝ) + u) / 10000 :=
    lt_of_not_ge fun hh => hn ⟨k,ξ,A k,he k,hh⟩
  have ht := sum_lt_sum_of_nonempty univ_nonempty hs
  rw [← sum_div, sum_add_distrib, ← Nat.cast_sum, quote_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at ht
  norm_num at ht
  linarith

theorem Pass.lower {u v z : ℕ} (h : Pass u z) (hv : v ≤ u) : Pass v z := by
  obtain ⟨k,ξ,A,he,hq⟩ := h
  refine ⟨k,ξ,A,he,le_trans ?_ hq⟩
  gcongr

section
variable {k : Fin 8} {A : Finset BWord} {ξ b : ℝ} {u t D : ℕ}

theorem opening_thin (hA : Eligible (first k) ξ A)
    (h : ((quote k : ℝ) + u) / 10000 ≤ initial A t) (hD : 1560 ≤ D) :
    ∃ B ⊆ A, Frame (first k) ξ width₀ B ∧
      ((quote k : ℝ) + u) / 10000 ≤ forecast D 1560 t [] B ∧
      forecast D 1560 t [] B ≤ ((quote k : ℝ) + u) / 10000 + 1 := by
  let f := fun u => Active.scale * word 1560 u (t : ResidueGroup 1560)
  have init (V : Finset BWord) : initial V t = ∑ u ∈ V, f u := by
    unfold initial refHead headLaw
    rw [mul_sum]
    rfl
  have ho (u : BWord) (hu : u ∈ A) : ones u ≤ 1560 :=
    (hA.2.2 u hu).2.2.1.trans (first_bound k).1.le
  have hf (u : BWord) (hu : u ∈ A) : f u ≤ 1 :=
    word_bound (ho u hu) ((first_ge k).trans (hA.2.2 _ hu).1.ge) _
  rw [init] at h
  obtain ⟨B,hB,hL,hU⟩ := thin A f (by positivity) h hf
  refine ⟨B,hB,?_,?_⟩
  · refine ⟨by norm_num [width₀],by norm_num [width₀],fun u hu => ?_⟩
    obtain ⟨hl,h₁,h₂,hξ,hx⟩ := hA.2.2 _ (hB hu)
    exact ⟨hl,⟨h₁,h₂⟩,hξ,by unfold width₀; linarith only [hx]⟩
  · rw [forecast_nil,sum_score_eq hD (fun u hu => ho u (hB hu))]
    change ((quote k : ℝ) + u)/10000 ≤ initial B t ∧ initial B t ≤ ((quote k : ℝ) + u)/10000 + 1
    rw [init]
    exact ⟨hL,hU⟩

theorem height_apply {k : Fin 8} {s r c : ℝ}
    (hh : Height D k b) (hx : Tail D s r c)
    (ht : 1 ≤ t) (hd : 12345 ≤ D)
    (ha : Eligible (first k) ξ A) (h : ((quote k : ℝ) + u)/10000 ≤ initial A t) :
    ∃ E a, Frame w41 ξ a E ∧ Track D t s r c E ∧
      ((quote k : ℝ) + u)/10000 - b ≤ mass D 6776 t E ∧
      mass D 6776 t E ≤ ((quote k : ℝ) + u)/10000 + 1 + b := by
  obtain ⟨B,_,hB,hL,hU⟩ := opening_thin ha h (D:=D) (by omega)
  have hwidth : width₀ + (39:ℕ)/2^100 < 1/2^67 + 1/2^79 := by norm_num [width₀]
  obtain ⟨F,hF,hb⟩ := Run.apply hh hB ht hwidth
  obtain ⟨E,hE,hFE,htr⟩ := hx.apply hF ht hd (by norm_num [width₀])
  rw [hFE] at hb
  change |mass D 6776 t E - forecast D 1560 t [] B| ≤ b at hb
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  exact ⟨E,_,hE,htr,by linarith only [hl,hL],by linarith only [hu,hU]⟩

end

#print axioms pass_of_mean
#print axioms Pass.lower
#print axioms opening_thin
#print axioms height_apply

def Costs (u : ℕ) : Prop :=
  u ≤ 180000 ∧ ∃ D : ℕ, 15922 ≤ D ∧ ∃ a b c C : ℝ, Tail D a b c ∧
    a+b+c ≤ 0.369 ∧ b+c ≤ 0.289 ∧ c ≤ 0.204 ∧
    Packed 7740 w41.date C ∧ seam C ≤ 0.161 ∧
    ∀ k : Fin 8, ∃ r, Height D k r ∧ r+a+b+c+0.774 ≤ ((quote k : ℝ) + u)/10000

variable {u t : ℕ}

theorem entry (hp : Costs u) (ht : 1 ≤ t) (h : Pass u (t % 3^1560)) :
    ∃ (A : Finset BWord) (ξ : ℝ), Restart.SeedAt ξ A ∧ 0 ≤ ξ ∧ ξ ≤ 3/4 ∧
      ∀ β : BWord → ℝ, Restart.Weighted A β → (∀ u ∈ A, β u = 1) →
        Mixed.Entry (Restart.total A β t) (Restart.B A β t) := by
  obtain ⟨hu₀,D,hd,a,b,c,C,hx,hsum,hs26,hs27,hs,hfee,hrows⟩ := hp
  obtain ⟨k,ξ,U,hU,hq⟩ := h
  rw [initial_mod] at hq
  obtain ⟨r,hr,hpay⟩ := hrows k
  obtain ⟨E,e,hE,htr,hL,hU'⟩ := height_apply hr hx ht (by omega) hU hq
  refine ⟨gate E,ξ,gate_seed hE,hU.1,hU.2.1,fun β hβ ho => ?_⟩
  have hm := total_gate hE (D:=D) (by omega) t ho
  have hl := seam_charge hE hs ht hd
  obtain ⟨h₁,h₂,h₃⟩ := htr
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₁
  obtain ⟨b₁,b₂⟩ := abs_le.mp h₂
  obtain ⟨c₁,c₂⟩ := abs_le.mp h₃
  obtain ⟨h25,h26,h27,_⟩ := grid_facts
  have hv := mass_gate_le hE (j:=27) (by decide) le_rfl (D:=D) (by omega) 7740 t
  have hu₁ : (u : ℝ) ≤ 180000 := by exact_mod_cast hu₀
  have hu : (quote k : ℝ) ≤ 110000 := by exact_mod_cast quote_upper k


  have g₁ := B_gate_le hE (j:=25) le_rfl (by decide) (D:=D) (by omega) t hβ
  have g₂ := B_gate_le hE (j:=26) (by decide) (by decide) (D:=D) (by omega) t hβ
  have g₃ := B_gate_le hE (j:=27) (by decide) le_rfl (D:=D) (by omega) t hβ
  rw [h25] at g₁
  rw [h26] at g₂
  rw [h27] at g₃
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hm,hl,hfee,hpay,hL,a₁,b₁,c₁]
  · linarith only [hm,hv,hU',hu,hu₁,hpay,a₂,b₂,c₂]
  · linarith only [hm,hl,hfee,hsum,g₁,a₁,b₁,c₁]
  · linarith only [hm,hl,hfee,hs26,g₂,b₁,c₁]
  · linarith only [hm,hl,hfee,hs27,g₃,c₁]

#print axioms entry

end CollatzLocal.Narrow.DensityRoute.Port.Calendar.Raised
end
