module
public import D37DeltaWinterPast
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Charge each number at the first date with h odd inputs. All its
binary extensions keep that date. One sum over the final period
therefore prices every intermediate cutoff exactly. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Pulse
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LowProof
open _root_.CollatzLocal.ShortAge (count_le)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def first (h u : ℕ) := (rich h u).filter fun x => u=0 ∨ J x (u-1)<h

theorem old_marks (h s : ℕ) :
    ((range (2^(s+1))).filter fun x => h ≤ J x s).card = 2*(rich h s).card := by
  rw [pow_succ, Nat.mul_two,card_filter, sum_range_add]
  have he (x : ℕ) : J (2^s+x) s = J x s := by
    simpa only [Nat.mul_one,Nat.add_comm x] using mark_shift s x 1
  simp only [he]
  rw [rich,card_filter,Nat.two_mul]

theorem split_marks (h s : ℕ) :
    (rich h (s+1)).card = (first h (s+1)).card + 2*(rich h s).card := by
  have he : (rich h (s+1)).filter (fun x => ¬ (s+1=0 ∨ J x (s+1-1)<h)) =
      (range (2^(s+1))).filter fun x => h ≤ J x s := by
    ext x
    simp only [rich,mem_filter,Nat.add_sub_cancel,Nat.succ_ne_zero,false_or,not_lt]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,t.2.trans (count_le x (Nat.le_succ s))⟩,t.2⟩⟩
  rw [← old_marks,← he,first,card_filter_add_card_filter_not]

theorem partition (h s : ℕ) :
    (∑ u ∈ range (s+1), (first h u).card * 2^(s-u)) = (rich h s).card := by
  induction s with
  | zero => simp [first]
  | succ s ih =>
    rw [sum_range_succ,split_marks,Nat.sub_self,pow_zero,Nat.mul_one,
       Nat.add_comm _ (first h (s+1)).card,← ih,mul_sum]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro i hi
    have hl := mem_range.mp hi
    rw [show s+1-i=s-i+1 by omega,pow_succ',Nat.mul_left_comm]

theorem congr_mark (x u i : ℕ) (hi : i≤u) : J (x%2^u) i = J x i := by
  rw [← mark_mod i (x%2^u),Nat.mod_mod_of_dvd x (pow_dvd_pow 2 hi),mark_mod]

open scoped Classical
noncomputable def date (h x : ℕ) := if r : ∃ i, h≤J x i then Nat.find r else 0

def Funded (h s x : ℕ) : Prop := ∃ u≤s, 2^u ≤ x ∧ h≤J x u

theorem assigned {x s h : ℕ} (hx : Funded h s x) :
    date h x ≤ s ∧ 2^(date h x) ≤ x ∧ x%2^(date h x) ∈ first h (date h x) := by
  obtain ⟨u,hu,hy,hj⟩ := hx
  have ex : ∃ i, h≤J x i := ⟨u,hj⟩
  rw [date,dite_eq_left ex]
  have hf : Nat.find ex ≤ u := Nat.find_min' ex hj
  refine ⟨hf.trans hu,(Nat.pow_le_pow_right (by decide) hf).trans hy,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩,?_⟩⟩
  · rw [mark_mod]; exact Nat.find_spec ex
  rcases Nat.eq_zero_or_pos (Nat.find ex) with h₀|h₀
  · exact .inl h₀
  right
  rw [congr_mark _ _ _ (Nat.sub_le ..)]
  exact lt_of_not_ge (Nat.find_min ex (by omega))

theorem history {x h s l H : ℕ} (hx : Odd x)
    (high : ∀ i < h, 2^16 ≤ collatzAccel^[i] x)
    (old : 2^l ≤ collatzAccel^[h] x) (now : x < 2^H)
    (cut : 2^H*196609^h ≤ 2^(s+l+16*h)) (afford : 196609^h ≤ 2^(16*h+l)) :
    Funded h s x := by
  obtain ⟨u,hu,hw⟩ := spent hx high
  have hc : 2^(u+16*h+l) ≤ 196609^h*x := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ old).trans hw
  have he : 2^(u+16*h+l) ≤ 2^(s+l+16*h) := hc.trans
    ((Nat.mul_le_mul_left _ now.le).trans (by rw [mul_comm];exact cut))
  have hlu := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp he
  refine ⟨u,by omega,?_,hu⟩
  rw [Nat.add_assoc,pow_add] at hc
  exact Nat.le_of_mul_le_mul_right (hc.trans
    (by rw [mul_comm (196609^h)];exact Nat.mul_le_mul_left x afford)) (by positivity)

#print axioms partition
#print axioms assigned
#print axioms history
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Pulse
end
