module

public import PlusClock

/-!
# The first cut with its full saved-clock information

Retain the Running witness in the seven-trit induction at the point of
first crossing. That witness can start the seventeen-trit induction.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.First
open Rise FourRoute.Ten.Tree Finset Renew
variable {w : ℕ → ℕ → ℕ} {c y : ℕ}

def Seed (h y : ℕ) : Prop :=
  2^h ≤ y ∧ y < 2^(h+2) ∧ ∃ c, Fast.Running c y

private theorem leaf (t : Fast.Table w) (h : ℕ) (hy : Fast.Running c y)
    (hl : 2^h ≤ y) (hu : y < 4*2^h) :
    Harvest 4 5 (3*2^h) (2^30 * w 1 5 ^ 5) (Seed h) y (w c y) := by
  have hh : y < 2^(h+2) := by rw [pow_add, mul_comm]; exact hu
  exact Harvest.stop (B:=0) (L:=6) (Active_return hy.active)
    ⟨hl,hh,c,hy⟩ (by omega) (t.bound c y hy.1)

private theorem tree (t : Fast.Table w) (h k : ℕ) :
    ∀ c y : ℕ, 2^13*2^h ≤ rank (Fast.reserve c) y + k → Fast.Running c y → y < 4*2^h →
      Harvest 4 5 (3*2^h) (2^30 * w 1 5 ^ 5) (Seed h) y (w c y) := by
  induction k with
  | zero =>
    intro c y hk hy hu
    have hr : rank (Fast.reserve c) y ≤ y * 2^13 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    exact leaf t h hy (by omega) hu
  | succ k ih =>
    intro c y hk hy hu
    rcases le_or_gt (2^h) y with hn | hn
    · exact leaf t h hy hn hu
    have top := ih _ _ (by have := hy.rank_rise; omega) hy.rise (by omega)
    rcases show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega with hr | hr | hr
    · exact top.rise (by decide) Fast.prices.1 (t.zero hy.1 hr)
    · have hw := t.one hy.1 hr
      rcases Nat.eq_zero_or_pos c with hc | hc
      · rw [ite_eq_left hc,add_zero] at hw
        exact top.rise (by decide) Fast.prices.1 hw
      rw [ite_eq_right hc.ne'] at hw
      have he := relation_one hr
      have hs := ih _ _ (by have := hy.rank_one hc hr; omega) (hy.one hc hr) (by omega)
      exact top.split hs hy.2.1 (step_one hy.2.2.1 hr) (by omega)
        (by decide) (by decide) Fast.prices.1 Fast.prices.2.1 hw
    · have hw := t.two hy.1 hr
      by_cases hc : c < 3
      · rw [ite_eq_left hc,add_zero] at hw
        exact top.rise (by decide) Fast.prices.1 hw
      rw [ite_eq_right hc] at hw
      have he := relation_two hr
      have hc' := le_of_not_gt hc
      have hs := ih _ _ (by have := hy.rank_two hc' hr; omega) (hy.two hc' hr) (by omega)
      exact top.split hs hy.2.1 (step_two hy.2.2.1 hr) (by omega)
        (by decide) (by decide) Fast.prices.1 Fast.prices.2.2 hw

theorem cut_bound {h : ℕ} (hl : 1 ≤ h) :
    ∃ S : Finset ℕ, Renew.Cut (Seed h) 5 S ∧ (2^h)^4 ≤ 2^40*S.card^5 := by
  obtain ⟨_,t⟩ := Fast.verified
  have lower : 2 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have ht := tree t h (2^13*2^h) 1 5 (Nat.le_add_left ..) Fast.start (by omega)
  exact ht.root t.tip (by decide +kernel)

theorem population {h k : ℕ} (hl : 1 ≤ h) (hk : 40 + 5*k ≤ 4*h) :
    ∃ S : Finset ℕ, Renew.Cut (Seed h) 5 S ∧ 2^k ≤ S.card := by
  obtain ⟨S,hs,hg⟩ := cut_bound hl
  refine ⟨S,hs,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (5 : ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 40)
  refine le_trans ?_ hg
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


theorem starters :
    ∃ S : Finset ℕ, Renew.Cut (Seed 38433) 5 S ∧ 2^30738 ≤ S.card :=
  population (by decide) (by decide)

#print axioms cut_bound
#print axioms population
#print axioms starters
end CollatzLocal.Narrow.RangePlus.First
end
