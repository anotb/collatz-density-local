module

public import PaceClock
public import PaceRead
public import RenewGrowth

/-!
# A cut of fast odd receivers

Stop at the first vertex at least 2^h. Its predecessor had smaller
height, so the receiver is below 2^(h+2). The whole cut is an
antichain for visits to odd parts. No initial doubling is used.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew.Fast

open Rise FourRoute.Ten.Tree Finset

variable {w : ℕ → ℕ → ℕ} {c y : ℕ}

theorem Table.zero (t : Table w) (hc : c ≤ 26) (hy : y % 3 = 0) :
    268435456 * w c y ≤ 88550676 * w (min 26 (c+4)) (4*y+1) := by
  have r := (t.rows c (y/3) hc).1
  rwa [show 3*(y/3) = y by omega, show 12*(y/3)+1 = 4*y+1 by omega] at r

theorem Table.one (t : Table w) (hc : c ≤ 26) (hy : y % 3 = 1) :
    268435456 * w c y ≤ 88550676 * w (min 26 (c+4)) (4*y+1) +
      (if c = 0 then 0 else 213249926 * w (c-1) (child y 2)) := by
  have r := (t.rows c (y/3) hc).2.1
  rwa [show 3*(y/3)+1 = y by omega, show 12*(y/3)+5 = 4*y+1 by omega,
    show 4*(y/3)+1 = child y 2 by unfold child; omega] at r

theorem Table.two (t : Table w) (hc : c ≤ 26) (hy : y % 3 = 2) :
    268435456 * w c y ≤ 88550676 * w (min 26 (c+4)) (4*y+1) +
      (if c < 3 then 0 else 371289686 * w (c-3) (child y 1)) := by
  have r := (t.rows c (y/3) hc).2.2
  rwa [show 3*(y/3)+2 = y by omega, show 12*(y/3)+9 = 4*y+1 by omega,
    show 2*(y/3)+1 = child y 1 by unfold child; omega] at r



def Receiver (h y : ℕ) : Prop :=
  Odd y ∧ 2^h ≤ y ∧ y < 2^(h+2) ∧
    ∃ r : ℕ, collatzAccel^[r] y = 1 ∧ 9*r ≤ 10*(h+2)

private theorem leaf (t : Table w) (h : ℕ) (hy : Running c y)
    (hl : 2^h ≤ y) (hu : y < 4*2^h) :
    Harvest 4 5 (3*2^h) (2^30 * w 1 5 ^ 5) (Receiver h) y (w c y) := by
  have hh : y < 2^(h+2) := by rw [pow_add, mul_comm]; exact hu
  exact Harvest.stop (B:=0) (L:=6) (Active_return hy.active)
    ⟨hy.2.2.1,hl,hh,hy.clock hh⟩ (by omega) (t.bound c y hy.1)

private theorem tree (t : Table w) (h k : ℕ) :
    ∀ c y : ℕ, 2^13*2^h ≤ rank (reserve c) y + k → Running c y → y < 4*2^h →
      Harvest 4 5 (3*2^h) (2^30 * w 1 5 ^ 5) (Receiver h) y (w c y) := by
  induction k with
  | zero =>
    intro c y hk hy hu
    have hr : rank (reserve c) y ≤ y * 2^13 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    exact leaf t h hy (by omega) hu
  | succ k ih =>
    intro c y hk hy hu
    rcases le_or_gt (2^h) y with hn | hn
    · exact leaf t h hy hn hu
    have top := ih _ _ (by have := hy.rank_rise; omega) hy.rise (by omega)
    rcases show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega with hr | hr | hr
    · exact top.rise (by decide) prices.1 (t.zero hy.1 hr)
    · have hw := t.one hy.1 hr
      rcases Nat.eq_zero_or_pos c with hc | hc
      · rw [ite_eq_left hc,add_zero] at hw
        exact top.rise (by decide) prices.1 hw
      rw [ite_eq_right hc.ne'] at hw
      have he := relation_one hr
      have hs := ih _ _ (by have := hy.rank_one hc hr; omega) (hy.one hc hr) (by omega)
      exact top.split hs hy.2.1 (step_one hy.2.2.1 hr) (by omega)
        (by decide) (by decide) prices.1 prices.2.1 hw
    · have hw := t.two hy.1 hr
      by_cases hc : c < 3
      · rw [ite_eq_left hc,add_zero] at hw
        exact top.rise (by decide) prices.1 hw
      rw [ite_eq_right hc] at hw
      have he := relation_two hr
      have hc' := le_of_not_gt hc
      have hs := ih _ _ (by have := hy.rank_two hc' hr; omega) (hy.two hc' hr) (by omega)
      exact top.split hs hy.2.1 (step_two hy.2.2.1 hr) (by omega)
        (by decide) (by decide) prices.1 prices.2.2 hw

theorem cut_bound {h : ℕ} (hl : 1 ≤ h) :
    ∃ S : Finset ℕ, Cut (Receiver h) 5 S ∧ (2^h)^4 ≤ 2^40*S.card^5 := by
  obtain ⟨_,t⟩ := verified
  have lower : 2 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have ht := tree t h (2^13*2^h) 1 5 (Nat.le_add_left ..) start (by omega)
  exact ht.root t.tip (by decide +kernel)

theorem population {h k : ℕ} (hl : 1 ≤ h) (hk : 40 + 5*k ≤ 4*h) :
    ∃ S : Finset ℕ, Cut (Receiver h) 5 S ∧ 2^k ≤ S.card := by
  obtain ⟨S,hs,hg⟩ := cut_bound hl
  refine ⟨S,hs,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (5 : ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 40)
  refine le_trans ?_ hg
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem receivers65536 :
    ∃ S : Finset ℕ, Cut (Receiver 65534) 5 S ∧ 2^52419 ≤ S.card :=
  population (by decide) (by decide)

#print axioms cut_bound
#print axioms population
#print axioms receivers65536
end CollatzLocal.Narrow.Renew.Fast
end
