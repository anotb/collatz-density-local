module
public import D37RidgeAssemble
public import D37RidgeReady
public import D37RidgeBase
public import D37Both

public import D37SummitOpen

/-! The return multiplicity is paid at the unique last high odd entry. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.Port.RidgeCount
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Gap
open Source.Contact.Ridge
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 700000


theorem prices {p : ℕ} (hl : 15681 ≤ p) (hh : p ≤ 27957) :
    Prices 771 14233 135040 19797 (16916+p) 7412 (63441+p) (63832+p)
      19999 120 300000 (3^8972) 14 19 (37618+p+19) := by
  constructor
  · exact DensityCarry.prices.odd
  · exact DensityCarry.prices.small
  · decide
  all_goals omega

theorem count {T b d p N : ℕ} {good : ℕ → Prop} (t : Table)
    (comp : ∀ E, Stage.Comparisons (Stage.Target E))
    (hx : Summit.Cell (Long.native T good) 1560 37 b d) (hd : 1602400 ≤ d)
    (hc : 60*37 + 8*b + T = 17757+p)
    (hv : TerminalVisits good (63441+p) (63832+p) 19999)
    (hl : 15681 ≤ p) (hh : p ≤ 27957) (hn : 4 ≤ N) :
    N ≤ 2^(37618+p) * (clockBand N).card := by
  rcases le_total N (2^300000) with hN|hN
  · refine (_root_.CollatzLocal.Narrow.Renew.ridge_finite hn hN).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨E,_,hi,hs⟩ := Summit.opening (p:=p) hx hd hc
  obtain ⟨B,hm,ha,hg⟩ := supply small (crossings t) hi (comp E)
  obtain ⟨v,h⟩ := pack (S:=kept B) (last small) hm ha hg hs hv
  exact last_after_cut (P:=37618+p) (G:=19) v (prices hl hh) (by omega) h hN

theorem rounded {P N : ℕ} (hp : 2 ≤ P)
    (h : 4 ≤ N → N ≤ 2^P * (clockBand N).card) :
    ⌊(1 / 2 ^ P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  rcases lt_or_ge N 4 with hn|hn
  · have hi : N < 2^P := hn.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hp)
    have hz : (1/2^P : ℚ)*N < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity), one_mul]
      exact_mod_cast hi
    rw [Nat.floor_eq_zero.mpr hz]
    exact Nat.zero_le _
  exact floor_of_count (h hn)

#print axioms prices
#print axioms count
#print axioms rounded
end CollatzLocal.Narrow.DensityRoute.Port.RidgeCount
end
