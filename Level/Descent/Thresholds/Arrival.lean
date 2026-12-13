module

public import Level.Descent.Thresholds.Tight
public import Level.Descent.Thresholds.Window
public import Level.Descent.Thresholds.Span

/-! Only one time is possible for each deviation and odd count. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

variable {z R e : ℕ} {S : Finset ℕ}

theorem pin_deviation (hz : 8192 ≤ z) (zu : z < 2 ^ 1101) (t : ℕ → ℕ)
    (h : ∀ x ∈ S, Pinned z (t x) x ∧ Window x (t x) R ∧ dev x (t x) = e) :
    harm S ≤ 48200 * (24 / (z : ℝ)) := by
  let J (x : ℕ) := oddCount x (t x)
  let U := S.image J
  have bound : U.card ≤ 48200 := by
    rcases U.eq_empty_or_nonempty with h0|hne
    · simp [h0]
    let m := U.min' hne
    obtain ⟨x,hx,he⟩ := mem_image.mp (show m ∈ U from min'_mem U hne)
    have hu : U ⊆ Ico m (m + 48200) := by
      intro i hi
      refine mem_Ico.mpr ⟨min'_le _ _ hi, ?_⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      have hi' := span (by omega) (h x hx).1 (h y hy).1
        (h x hx).2.1.1 (h y hy).2.1.1 ((h x hx).2.2.trans (h y hy).2.2.symm)
      rw [← he]
      exact hi'
    exact (card_le_card hu).trans (by simp)
  have hh (i : ℕ) (_ : i ∈ U) :
      harm (S.filter fun x => J x = i) ≤ 24 / (z : ℝ) := by
    refine pin_tight (t := 2 * i + 53300 - e) (k := i) hz zu ?_
    intro x hx
    obtain ⟨hm,hi⟩ := mem_filter.mp hx
    obtain ⟨hp,hw,he⟩ := h x hm
    have he' : 2 * i + 53300 - e = t x := by
      unfold J at hi
      unfold dev at he
      unfold Window at hw
      omega
    rw [he']
    exact ⟨hp,hi⟩
  apply le_trans (harm_total _ (fun _ hx => mem_image_of_mem J hx) hh)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)

theorem pin_interval (hz : 8192 ≤ z) (zu : z < 2 ^ 1101) (t : ℕ → ℕ)
    (h : ∀ x ∈ S, Pinned z (t x) x ∧ Window x (t x) R) :
    harm S ≤ (↑(177301 - 54 * R) : ℝ) * (48200 * (24 / (z : ℝ))) := by
  let f x := dev x (t x)
  have hf (x : ℕ) (hx : x ∈ S) : f x ∈ range (177301 - 54 * R) := by
    have hs := (h x hx).2
    unfold Window at hs
    apply mem_range.mpr
    unfold f dev
    omega
  rw [← card_range (177301 - 54 * R)] -- the possible values of the signed deviation
  apply harm_total f hf
  intro e _
  apply pin_deviation (R := R) (e := e) hz zu t
  intro x hx
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  exact ⟨(h _ hm).1,(h _ hm).2,he⟩

end CollatzLocal.Descent.Record
end
