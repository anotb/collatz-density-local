module
public import FanRiverFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Source Source.Contact
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {k : Kernel} {p : k.Rule} {m n j T M X y : ℕ}

def rate (y : ℕ) := (y:ℝ)^(-exponent)
def marked (j y : ℕ) := band j ≤ y ∧ collatzAccel y < 3*band j
def toll (k : Kernel) (T y : ℕ) :=
  ∑ j ∈ range (roofAt T), if marked j y then rate y*k.drop j y 0 else 0

theorem rate_nn (y : ℕ) : 0 ≤ rate y := by unfold rate; positivity
theorem toll_nn (k : Kernel) (T y : ℕ) : 0 ≤ toll k T y := by
  apply sum_nonneg
  intro j _
  split
  · exact mul_nonneg (rate_nn _) (k.drop_bounds _ _ (by decide)).1
  · exact le_rfl

theorem cost (k : Kernel) (hy : y < roofAt T) (m : ℕ) :
    reserve k m (depth (collatzAccel y)-1) y ≤
      reserve k m (depth y) y + toll k T y := by
  let n := depth (collatzAccel y)-1
  have hd : depth y ≤ roofAt T := (depth_le _).trans hy.le
  let f := fun j => if marked j y then rate y*k.drop j y 0 else 0
  have fn (j : ℕ) : 0 ≤ f j := by
    unfold f
    split
    · exact mul_nonneg (rate_nn _) (k.drop_bounds _ _ (by decide)).1
    · exact le_rfl
  by_cases hm : depth y ≤ n
  · have ha : Antitone (fun j => k.gain j y 0) :=
      antitone_nat_of_succ_le (fun j => k.val_decrease j y (by decide) zero_le_one)
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (ha hm) (mul_nonneg (wave_bounds _).1 (rate_nn _)))
      (toll_nn k T y)
  have hi : ∀ a, n ≤ a → a ≤ depth y →
      reserve k m n y ≤ reserve k m a y + ∑ j ∈ range a, f j := by
    intro a ha
    induction a,ha using Nat.le_induction with
    | base =>
      intro _
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => fn j)
    | succ j hj ih =>
      intro hd'
      have he : marked j y := by
        refine ⟨depth_iff.mp hd',?_⟩
        rw [← band_grow]
        exact lt_of_not_ge (fun h => by
          have hh := depth_iff.mpr h
          unfold n at hj
          omega)
      have h₀ : 0 ≤ rate y*k.drop j y 0 :=
        mul_nonneg (rate_nn _) (k.drop_bounds j y (by decide)).1
      have hs : reserve k m j y - reserve k m (j+1) y ≤ f j := by
        rw [reserve,reserve,← mul_sub,mul_assoc]
        simp only [f,he,ite_true]
        exact mul_le_of_le_one_left h₀ (wave_bounds _).2
      refine (ih (by omega)).trans ?_
      rw [sum_range_succ]
      linarith only [hs]
  exact (hi (depth y) (by omega) le_rfl).trans (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (range_mono hd) (fun j _ _ => fn j)))

def entry (k : Kernel) (T y : ℕ) :=
  if Arrive T 0 y then rate y*k.value y 0 else 0

def refund (k : Kernel) (y : ℕ) :=
  if Odd y ∧ y<3^23 ∧ 3^23≤collatzAccel y then rate y*k.value y 0 else 0

def discardAt (M X y : ℕ) := if 0 < y ∧ y < 2^X then wave M*rate y else 0

def Root (T M X y : ℕ) : Prop := Arrive T M y ∧ 2^X ≤ y ∧ y < 2^T
def Top (T M y : ℕ) : Prop := Arrive T (age T y) y ∧ age T y ≤ M ∧ 2^T ≤ y

def rootPrice (T M X y : ℕ) :=
  if Root T M X y then wave M*rate y else 0

def topPrice (T M y : ℕ) :=
  if Top T M y then wave (age T y)*rate y else 0

def outside (k : Kernel) (T M X y : ℕ) :=
  offered k T M y + refund k y + discardAt M X y + rootPrice T M X y + topPrice T M y

theorem outside_nn (k : Kernel) (T M X y : ℕ) :
    0 ≤ offered k T M y ∧ 0 ≤ refund k y ∧ 0 ≤ discardAt M X y ∧
    0 ≤ rootPrice T M X y ∧ 0 ≤ topPrice T M y := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [offered]; split; exact reserve_nn k _ _ _; exact le_rfl
  · rw [refund]; split; exact mul_nonneg (rate_nn _) (k.value_nonneg _ (by decide)); exact le_rfl
  all_goals
    simp only [discardAt,rootPrice,topPrice]
    split
    · exact mul_nonneg (wave_bounds _).1 (rate_nn _)
    · exact le_rfl

theorem covers (k : Kernel) (X : ℕ) (a : Arrive T m y) (hm : m ≤ M) :
    reserve k m (depth y) y ≤ outside k T M X y := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := outside_nn k T M X y
  unfold outside
  by_cases hl : y<3^23
  · have hh : 3^23 ≤ collatzAccel y := by
      cases a with
      | start _ _ h => omega
      | child _ h => exact h
    have hr : reserve k m (depth y) y ≤ refund k y := by
      rw [refund,ite_eq_left (And.intro a.odd ⟨hl,hh⟩)]
      exact (reserve_cap k _ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (rate_nn y) (wave_bounds m).2)
        (k.value_nonneg _ (by decide)))
    linarith only [hr,h₁,h₃,h₄,h₅]
  by_cases hu : 2^T ≤ y
  · have hh : Top T M y := by rw [Top,a.date]; exact ⟨a,hm,hu⟩
    have hr : reserve k m (depth y) y ≤ topPrice T M y := by
      rw [topPrice,ite_eq_left hh,a.date]; exact reserve_max k _ _ _
    linarith only [hr,h₁,h₂,h₃,h₄]
  rcases hm.eq_or_lt with he|hm
  · subst M
    by_cases hz : y<2^X
    · have hr : reserve k m (depth y) y ≤ discardAt m X y := by
        rw [discardAt,ite_eq_left (And.intro a.odd.pos hz)]; exact reserve_max k _ _ _
      linarith only [hr,h₁,h₂,h₄,h₅]
    · have hr : reserve k m (depth y) y ≤ rootPrice T m X y := by
        have hh : Root T m X y := ⟨a,le_of_not_gt hz,lt_of_not_ge hu⟩
        rw [rootPrice,ite_eq_left hh]; exact reserve_max k _ _ _
      linarith only [hr,h₁,h₂,h₃,h₅]
  · have hh : Active T M y := by
      rw [Active,a.date]; exact ⟨a,le_of_not_gt hl,lt_of_not_ge hu,hm⟩
    rw [offered,ite_eq_left hh,a.date]
    linarith only [h₂,h₃,h₄,h₅]

theorem charges (k : Kernel) (M X : ℕ) (hy : y < roofAt T) :
    entry k T y + paid k T M y ≤ outside k T M X y + toll k T y := by
  by_cases hs : Arrive T 0 y
  · have hp := hs.finish
    change collatzAccel y < 3^23 at hp
    have ha : ¬(Active T M (collatzAccel y) ∧ Step y) := fun h => (not_lt_of_ge h.1.2.1) hp
    have hd : depth (collatzAccel y) = 0 := by
      have hh : ¬ 0 < depth (collatzAccel y) := fun h => (not_lt_of_ge (depth_pos.mp h)) hp
      omega
    have he := cost k hy 0
    rw [hd,Nat.zero_sub,reserve_init] at he
    rw [entry,paid,ite_eq_left hs,ite_eq_right ha,add_zero]
    exact he.trans (add_le_add (covers k X hs (Nat.zero_le M)) le_rfl)
  rw [entry,ite_eq_right hs,zero_add,paid]
  split
  · rename_i h
    have ha := Arrive.child h.1.1 h.1.2.1 h.1.2.2.1 h.2
    exact (cost k hy _).trans (add_le_add (covers k X ha h.1.2.2.2) le_rfl)
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := outside_nn k T M X y
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄) h₅)
      (toll_nn k T y)

theorem net (h : Law p) (T M X : ℕ) :
    (∑ y ∈ range (roofAt T), entry k T y) ≤
      (∑ y ∈ range (roofAt T), refund k y) +
      (∑ y ∈ range (roofAt T), discardAt M X y) +
      (∑ y ∈ range (roofAt T), rootPrice T M X y) +
      (∑ y ∈ range (roofAt T), topPrice T M y) +
      ∑ y ∈ range (roofAt T), toll k T y := by
  have hh := sum_le_sum (s:=range (roofAt T))
    (fun y hy => charges k M X (mem_range.mp hy))
  simp only [outside,sum_add_distrib] at hh
  linarith only [hh,balance h T M]

#print axioms net
end
end CollatzLocal.Narrow.DensityRoute.Port.River
end
