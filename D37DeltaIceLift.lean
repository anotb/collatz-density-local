module
public import D37DeltaIceCarry
public import D37DeltaQuadWave
public import D37DeltaQuadLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! If every value of the new coordinates is free, only the old coordinates
constrain the expansion. Apply that observation to the complete carry interval. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real Gauss
open scoped Pointwise
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
set_option exponentiation.threshold 500000

private theorem more {F : ℝ → ℝ} {R : ℕ → ℕ → Prop} {s t : Finset ℕ}
    (shape : Shape F) (g : Expands F s R) (hs : s.Nonempty) (ht : t.Nonempty) :
    Expands F (s ×ˢ t) (fun x y => R x.1 y.1) := by
  classical
  intro u hu v hv h
  let a := u.image Prod.fst
  let b := s.filter fun y => ∃ x ∈ a, R x y
  have ha : a ⊆ s := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hu hw)).1
  have hb : b ⊆ s := filter_subset ..
  have hu' : u ⊆ a ×ˢ t :=
    fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,(mem_product.mp (hu hx)).2⟩
  have hv' : b ×ˢ t ⊆ v := by
    intro y hy
    obtain ⟨hy₀,hy₁⟩ := mem_product.mp hy
    obtain ⟨hy₂,x,hx,hxy⟩ := mem_filter.mp hy₀
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact h w hw y (mem_product.mpr ⟨hy₂,hy₁⟩) hxy
  have aux := g a ha b hb (fun x hx y hy hxy => mem_filter.mpr ⟨hy,x,hx,hxy⟩)
  have ps : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have pt : 0 < (t.card : ℝ) := by exact_mod_cast card_pos.mpr ht
  have pos : 0 < ((s ×ˢ t).card : ℝ) := by rw [card_product,Nat.cast_mul]; positivity
  have eq (c : Finset ℕ) :
      (↑(c ×ˢ t).card : ℝ)/(s ×ˢ t).card = (c.card:ℝ)/s.card := by
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    field_simp
  have lu : (u.card : ℝ)/(s ×ˢ t).card ≤ (a.card:ℝ)/s.card := by
    rw [← eq a]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu')) pos.le
  have lv : (b.card : ℝ)/s.card ≤ (v.card:ℝ)/(s ×ˢ t).card := by
    rw [← eq b]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hv')) pos.le
  refine (shape.mono ?_ ?_ lu).trans (aux.trans lv)
  · exact ⟨by positivity,(div_le_one pos).mpr (Nat.cast_le.mpr (card_le_card hu))⟩
  · exact ⟨by positivity,(div_le_one ps).mpr (Nat.cast_le.mpr (card_le_card ha))⟩

theorem project51 {n : ℕ} {F : ℝ → ℝ} {U : Finset ℤ} (shape : Shape F)
    (g : Expands F (range (2^n)) (shifts n U)) :
    Expands F (range (2^(n+13))) (shifts n U) := by
  have h := more (t:=range (2^13)) shape g
    ⟨0,mem_range.mpr (Nat.two_pow_pos n)⟩ ⟨0,mem_range.mpr (by decide)⟩
  refine h.transport _ _ (pack_bij n 13) (pack_bij n 13) ?_
  intro x hx y hy hr
  obtain ⟨v,hv,he⟩ := hr
  have eq (w : ℕ × ℕ) : (Gauss.pack n w:ℤ) ≡ w.1 [ZMOD 2^n] := by
    unfold Gauss.pack
    push_cast
    rw [Int.modEq_iff_dvd]
    exact ⟨-(w.2:ℤ),by ring⟩
  exact ⟨v,hv,((eq x).add_right _).trans (he.trans (eq y).symm)⟩

theorem single51 {e r c b o l z a' ζ : ℕ} {S : Finset ℕ}
    (h : HeaderInput e r c) (key : Correction z a' ζ o b l S)
    (hb : b ≤ 51) (hc : 4601 ≤ c) (hl : 6*c+26 < l) :
    Expands (shift (679/512)) (range (2^64))
      (fun x y => (y:ℤ)-x ∈ wideSet b o c S (rows 51 e r c)) := by
  have radius : Clip.Radius 51 5 ((679:ℝ)/512) :=
    Clip.Quad.Wave.sound Clip.Quad.Wave.allRows (by decide) (by decide) (by decide +kernel)
  have g := complete_radius (n:=51) (p:=0) (v:=5) (by decide) h.size (by decide) (h.hi 51) radius
  apply (project51 (shift_shape (by norm_num)) g).mono
  intro x hx y hy he
  exact key.wide hb hc hl (rows_bound 51 e r c) (mem_range.mp hx) (mem_range.mp hy) he

#print axioms project51
#print axioms single51
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
