module

public import Level.Count.Main.Count
public import Level.Count.Tree.Tree

/-!
# Counting the union of the source families

For each leaf the inverse construction selects one receiver. A start
in two of the source families would visit two different leaves.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset Five CollatzPosDens.Level.FixedTime

variable {N t : ℕ}

private theorem visit_injective (ht : 0 < t) (hs : ¬ TPeriodic t)
    {V : Finset BWord} (hV : ∀ v ∈ V, BValid (t : ℚ) v) :
    Set.InjOn (clockSrc t) (V : Set BWord) := by
  intro u hu v hv he
  have h₁ := clockSrc_eq ht (hV u hu)
  have h₂ := clockSrc_eq ht (hV v hv)
  rw [he] at h₁
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact (hs (tPeriodic_of_bsrc_eq ht h h₁ h₂)).elim
  · exact eq_of_bsrc_eq ht h h₁ h₂
  · exact (hs (tPeriodic_of_bsrc_eq ht h h₂ h₁)).elim

theorem VisitPack.count (h : VisitPack N t) (ht : Timed t) (hN : 3 * t ≤ N) :
    ∃ U : Finset ℕ, N ≤ 2 ^ 266 * t * U.card ∧ U ⊆ clockBand N ∧
      ∀ n ∈ U, ∃ j : ℕ, tmap^[j] n = t := by
  obtain ⟨V,hm,hV⟩ := h
  have ht0 : 0 < t := lt_of_lt_of_le (by decide) ht.large
  refine ⟨V.image (clockSrc t), ?_, ?_, ?_⟩
  · rw [card_image_of_injOn (visit_injective ht0 ht.simple fun v hv => (hV v hv).1)]
    have hb : (3 / 2 ^ (266 : ℕ) : ℝ) * N ≤ (V.card : ℝ) * (2.5 * t) := by
      refine (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N)).trans ?_
      rw [sum_mul]
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := V) (fun v hv => (hV v hv).2.2.2.2.1)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hb
    have h1 : (N : ℝ) ≤ 2 ^ (266 : ℕ) * t * (V.card : ℝ) := by
      linarith only [hb, Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast h1
  · intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨valid,last,off,mn,mx,ex⟩ := hV v hv
    exact visit_mem ht hN valid last off mn mx ex
  · intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    exact ⟨v.length,tmap_iterate_of_bsrc ht0 (clockSrc_eq ht0 (hV v hv).1)⟩

/-- No forward trajectory visits two distinct members of the family. -/
def Separated (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z i j : ℕ, tmap^[i] z = x → tmap^[j] z = y → x = y

theorem union_count {A : Finset ℕ} {L R : ℕ} (hA : Separated A) (hL : 2 ^ L ≤ A.card)
    (hu : ∀ x ∈ A, ∃ U : Finset ℕ, N ≤ 2 ^ (R + L) * U.card ∧ U ⊆ clockBand N ∧
      ∀ n ∈ U, ∃ j : ℕ, tmap^[j] n = x) :
    N ≤ 2 ^ R * (clockBand N).card := by
  classical
  choose! U hU using hu
  have hd : (A : Set ℕ).PairwiseDisjoint U := by
    intro x hx y hy hne
    refine disjoint_left.mpr fun z hzx hzy => hne ?_
    obtain ⟨i,hi⟩ := (hU x hx).2.2 z hzx
    obtain ⟨j,hj⟩ := (hU y hy).2.2 z hzy
    exact hA x hx y hy z i j hi hj
  have sub : A.biUnion U ⊆ clockBand N := by
    intro n hn
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hn
    exact (hU x hx).2.1 h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ L)
  calc
    _ ≤ A.card * N := Nat.mul_le_mul_right N hL
    _ = ∑ _x ∈ A, N := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ x ∈ A, 2 ^ (R + L) * (U x).card := sum_le_sum (fun x hx => (hU x hx).1)
    _ = 2 ^ (R + L) * (A.biUnion U).card := by rw [← mul_sum,card_biUnion hd]
    _ ≤ 2 ^ (R + L) * (clockBand N).card := Nat.mul_le_mul_left _ (card_le_card sub)
    _ = _ := by rw [Nat.add_comm R, pow_add, Nat.mul_assoc]

theorem scale_gap {u v w : ℕ} (ht : t ≤ 2 ^ v) (hn : 2 ^ w ≤ N)
    (hw : u + v = w) : 2 ^ u * t ≤ N := by
  rw [← hw, pow_add] at hn
  exact (Nat.mul_le_mul_left _ ht).trans hn

theorem scale_price {t u v w : ℕ} (ht : t ≤ 2 ^ v) (hw : u + v = w) :
    2 ^ u * t ≤ 2 ^ w := by
  rw [← hw, pow_add]
  exact Nat.mul_le_mul_left _ ht

theorem from_receivers {A : Finset ℕ} (hN : 2 ^ 435861 ≤ N) (hA : Separated A)
    (hL : 2 ^ 16144 ≤ A.card)
    (hr : ∀ x ∈ A, ∃ t : ℕ, t ≤ 2 ^ 431698 ∧ Timed t ∧
      (∃ k : ℕ, tmap^[k] t = x) ∧ VisitPack N t) :
    N ≤ 2 ^ 415820 * (clockBand N).card := by
  refine union_count hA hL ?_
  intro x hx
  obtain ⟨t,ht,htm,⟨k,hk⟩,hv⟩ := hr x hx
  have hsmall : 3 * t ≤ N := (Nat.mul_le_mul_right t (by decide : 3 ≤ 2 ^ 2)).trans
    (scale_gap ht ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 431700 ≤ 435861)).trans hN) (by decide))
  obtain ⟨U,hc,hs,hu⟩ := hv.count htm hsmall
  refine ⟨U, hc.trans (Nat.mul_le_mul_right _ ?_), hs, fun n hn => ?_⟩
  · exact scale_price ht (by decide)
  · obtain ⟨j,hj⟩ := hu n hn
    exact ⟨k+j, by rw [Function.iterate_add_apply,hj,hk]⟩

end CollatzLocal.Narrow
end
