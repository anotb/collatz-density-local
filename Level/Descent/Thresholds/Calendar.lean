module

public import Level.Descent.Thresholds.CalendarDate
public import Level.Descent.Thresholds.Capture

/-!
# Harmonic count with a receiver-dependent price

Keep the two calendar counts separate from the price for a prescribed
time and odd count. The aggregate receiver estimate is interchangeable.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record.Calendar

open Finset CollatzLocal.Rival CollatzLocal.Slide

variable {S : Finset ℕ} {z R n e : ℕ} {a Q : ℝ} {A : ℕ → ℝ}

/-- The local estimate can use the final minimum and its exact endpoint. -/
def Tariff (A : ℕ → ℝ) : Prop :=
  ∀ (z t k : ℕ) (U : Finset ℕ), 2 ^ 16 ≤ z → z < 2 ^ 1101 → Steep 27 43 z →
    (∀ x ∈ U, Pinned z t x ∧ oddCount x t = k ∧ Low 27 43 x t ∧ advance x t = z) →
      harm U ≤ A z

private theorem deviation (hz : 8192 ≤ z) (ha : 0 ≤ a)
    (hp : ∀ {j k : ℕ} {U : Finset ℕ},
      (∀ x ∈ U, Pinned z j x ∧ oddCount x j = k ∧ Low 27 43 x j ∧ advance x j = z) →
      harm U ≤ a)
    (t : ℕ → ℕ)
    (h : ∀ x ∈ S, Arrival x (t x) ∧ advance x (t x) = z ∧ dev x (t x) = e) :
    harm S ≤ 48200 * a := by
  let J (x : ℕ) := oddCount x (t x)
  let U := S.image J
  have pinned (x : ℕ) (hx : x ∈ S) : Pinned z (t x) x := by
    rw [← (h x hx).2.1]
    exact (h x hx).1.old.2.1
  have nonneg (x : ℕ) (hx : x ∈ S) : t x ≤ 2 * oddCount x (t x) + 53300 := by
    have := (h x hx).1.early
    omega
  have bound : U.card ≤ 48200 := by
    rcases U.eq_empty_or_nonempty with h0|hne
    · simp [h0]
    let m := U.min' hne
    obtain ⟨x,hx,he⟩ := mem_image.mp (show m ∈ U from min'_mem U hne)
    have hu : U ⊆ Ico m (m + 48200) := by
      intro i hi
      refine mem_Ico.mpr ⟨min'_le _ _ hi, ?_⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      have hi' := span (by omega) (pinned x hx) (pinned y hy)
        (nonneg x hx) (nonneg y hy) ((h x hx).2.2.trans (h y hy).2.2.symm)
      rw [← he]
      exact hi'
    exact (card_le_card hu).trans (by simp)
  have hh (i : ℕ) (_ : i ∈ U) : harm (S.filter fun x => J x = i) ≤ a := by
    apply hp (j := 2 * i + 53300 - e) (k := i)
    intro x hx
    obtain ⟨hm,hi⟩ := mem_filter.mp hx
    obtain ⟨ho,hz',he⟩ := h x hm
    have he' : 2 * i + 53300 - e = t x := by
      have := nonneg x hm
      unfold J at hi
      unfold dev at he
      omega
    rw [he']
    exact ⟨pinned _ hm, hi, ho.low, hz'⟩
  apply le_trans (harm_total _ (fun _ hx => mem_image_of_mem J hx) hh)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) ha

theorem pin_interval (hz : 8192 ≤ z) (hr : 2 ^ R ≤ z) (ha : 0 ≤ a)
    (hp : ∀ {j k : ℕ} {U : Finset ℕ},
      (∀ x ∈ U, Pinned z j x ∧ oddCount x j = k ∧ Low 27 43 x j ∧ advance x j = z) →
      harm U ≤ a)
    (t : ℕ → ℕ) (h : ∀ x ∈ S, Arrival x (t x) ∧ advance x (t x) = z) :
    harm S ≤ (width R : ℝ) * 48200 * a := by
  let f x := dev x (t x)
  let I := Ico (firstDate R) (firstDate R + width R)
  have hf (x : ℕ) (hx : x ∈ S) : f x ∈ I :=
    (h x hx).1.interval (by rw [(h x hx).2]; exact hr)
  have hm : I.card = width R := by simp [I]
  rw [mul_assoc, ← hm]
  apply harm_total f hf
  intro e _
  apply deviation (e := e) hz ha hp t
  intro x hx
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  exact ⟨(h _ hm).1,(h _ hm).2,he⟩

theorem levy (hr : 16 ≤ R) (ha : ∀ z, 0 ≤ A z) (hp : Tariff A)
    (t f : ℕ → ℕ) (h : ∀ x ∈ S, Arrival x (t x) ∧ f x = advance x (t x) ∧ 2 ^ R ≤ f x) :
    harm S ≤ (width R : ℝ) * 48200 * ∑ z ∈ S.image f, A z := by
  rw [harm_groups f (U := S.image f) (fun _ hx => mem_image_of_mem _ hx), mul_sum]
  refine sum_le_sum fun z hz => ?_
  have hb : 2 ^ R ≤ z ∧ z < 2 ^ 1101 ∧ Steep 27 43 z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hc,he,hw⟩ := h x hx
    exact ⟨hw, he ▸ hc.old.2.2.1, he ▸ hc.old.2.2.2.2.1⟩
  have hz' := (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans hb.1
  refine pin_interval (by omega) hb.1 (ha z) (fun {j k U} => hp z j k U hz' hb.2.1 hb.2.2)
    t ?_
  intro x hx
  obtain ⟨hm, he⟩ := mem_filter.mp hx
  exact ⟨(h x hm).1, (h x hm).2.1.symm.trans he⟩

/-- An aggregate bound for the cost of the receivers at or above rank n+4. -/
def Aggregate (A : ℕ → ℝ) (n : ℕ) (Q : ℝ) : Prop :=
  ∀ S : Finset ℕ, (∀ z ∈ S, 2 ^ (n + 4) ≤ z ∧ z % 3 ≠ 0 ∧ Steep 27 43 z) →
    ∑ z ∈ S, A z ≤ Q

theorem high (hn : 16 ≤ n + 4) (ha : ∀ z, 0 ≤ A z) (hp : Tariff A)
    (htotal : Aggregate A n Q) (t : ℕ → ℕ)
    (h : ∀ x ∈ S, Arrival x (t x) ∧ 2 ^ (n + 4) ≤ advance x (t x)) :
    harm S ≤ (width (n + 4) : ℝ) * 48200 * Q := by
  let f x := advance x (t x)
  apply le_trans (levy hn ha hp t f (fun x hx => ⟨(h x hx).1,rfl,(h x hx).2⟩))
  refine mul_le_mul_of_nonneg_left (htotal _ ?_) (by positivity)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hc,he⟩ := h x hx
  exact ⟨he,hc.old.2.2.2.1,hc.old.2.2.2.2.1⟩

theorem above_only (hn : 16 ≤ n + 4) (ha : ∀ z, 0 ≤ A z) (hp : Tariff A)
    (htotal : Aggregate A n Q)
    (h : ∀ x ∈ S, Source x ∧ ∀ i, 2 ^ (n + 4) ≤ advance x i) :
    harm S ≤ 0.011 + (width (n + 4) : ℝ) * 48200 * Q := by
  classical
  let U := S.filter fun x => ¬Alert x
  choose! t ht using (show ∀ x ∈ U, ∃ i, Arrival x i from by
    intro x hx
    exact final_record (h x (mem_filter.mp hx).1).1 (mem_filter.mp hx).2)
  rw [harm_parts S Alert]
  refine add_le_add (alert_cost fun x hx => (mem_filter.mp hx).2) (high hn ha hp htotal t ?_)
  intro x hx
  exact ⟨ht x hx, (h x (mem_filter.mp hx).1).2 _⟩

end CollatzLocal.Descent.Record.Calendar
end
