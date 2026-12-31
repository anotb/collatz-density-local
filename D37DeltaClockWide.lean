module

public import D37GrainResult
public import D37RelayRoute
public import D37RelayCull
public import D37Clock29Count

/-! Keep the first low contact from the eighteen-trit relay. The earlier
credit certificate and the short clock below 3^23 apply to the same
terminal. Only the source field in the offers needs a smaller age. -/

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.DeltaClockWide
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Gap
open Source.Contact.Secondary
open RelayCount (kept term price beginCap five)

set_option maxHeartbeats 7800000
set_option maxRecDepth 22000
set_option exponentiation.threshold 600000

/-- The supported grid in Grain, without importing the former header. -/
theorem available : ∃ w, Growth.Support w := by
  obtain ⟨w,t,lo,hi⟩ := RangePlus.Wide.supported
  refine ⟨w,lo,hi,?_⟩
  intro i y h
  obtain ⟨h₀,h₁,h₂⟩ := t.rows i (y/3) h
  rcases (show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega) with hy|hy|hy
  · rw [show 3*(y/3)=y by omega,show 12*(y/3)+1=4*y+1 by omega] at h₀
    rw [ite_eq_right (show ¬ (y%3≠0 ∧ 0 < i) from fun hw => hw.1 hy),add_zero]
    exact h₀
  · rw [show 3*(y/3)+1=y by omega,show 12*(y/3)+5=4*y+1 by omega,
      show 4*(y/3)+1=Growth.first y by unfold Growth.first;split <;> omega] at h₁
    rw [Growth.rSide,Growth.side,ite_eq_left hy,ite_eq_left hy]
    by_cases hz : i=0
    · rw [ite_eq_right (show ¬ (y%3≠0 ∧ 0 < i) from fun h => (not_lt_of_ge hz.le) h.2)]
      rw [ite_eq_left hz] at h₁
      exact h₁
    · rw [ite_eq_left (show y%3≠0 ∧ 0 < i from ⟨by omega,by omega⟩)]
      rw [ite_eq_right hz] at h₁
      exact h₁
  · rw [show 3*(y/3)+2=y by omega,show 12*(y/3)+9=4*y+1 by omega,
      show 2*(y/3)+1=Growth.first y by unfold Growth.first;split <;> omega] at h₂
    have hne : y%3≠1 := by omega
    rw [Growth.rSide,Growth.side,ite_eq_right hne,ite_eq_right hne]
    by_cases hz : i=0
    · rw [ite_eq_right (show ¬ (y%3≠0 ∧ 0 < i) from fun h => (not_lt_of_ge hz.le) h.2)]
      rw [ite_eq_left hz] at h₂
      exact h₂
    · rw [ite_eq_left (show y%3≠0 ∧ 0 < i from ⟨by omega,by omega⟩)]
      rw [ite_eq_right hz] at h₂
      exact h₂

theorem growth : Source.Contact.Secondary.Routed := by
  obtain ⟨w,h⟩ := available
  exact Growth.routes h

theorem crossings (t : Table) : 0.000342 ≤ ∑ y ∈ sources, ticket y :=
  production t DurCheck.rows.profile growth


private theorem small : Small := by
  intro z ho hz
  obtain ⟨i,hi,he⟩ := _root_.CollatzLocal.ShortAge.low z ho hz
  exact ⟨i,by omega,he⟩

/-- Use the actual relay contact date instead of the weakened old clock. -/
theorem age {x : ℕ} (hx : Terminal x) :
    ∃ i ≤ 130517, collatzAccel^[i] x = 1 := by
  obtain ⟨r,hr,hz,_⟩ := hx.done
  obtain ⟨i,hi,he⟩ := _root_.CollatzLocal.ShortAge.low _ (Source.odd_iter hx.odd r) hz
  exact ⟨i+r,by omega,by rw [Function.iterate_add_apply,he]⟩

theorem initial {N : ℕ} (hn : 4 ≤ N) (hN : N ≤ 2^470000) :
    N ≤ 2^44430 * (clockBand N).card := by
  rcases lt_or_ge N (2^18) with h|h
  · refine h.le.trans ?_
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 18 ≤ 44430)).trans
      (Nat.le_mul_of_pos_right _ (Renew.RidgeBase.nonempty hn))
  exact Renew.interpolate (k:=12) (by decide) (RangePlus.Wide.power N h) hN (by decide)

variable {B E : Finset ℕ} {p : ℕ}

private theorem supply (t : Table) (hi : Stage.fraction 2091 E ≤ beginCap)
    (hs : Stage.Comparisons (Stage.Target E)) :
    ∃ B : Finset ℕ, (1 ≤ (2:ℚ)^771*mass (kept B)) ∧
      ∀ x ∈ kept B, Stage.Reach (Stage.Target E) x 19797 6881 20410 292 55 := by
  obtain ⟨B,hb,h⟩ := five hi hs
  refine ⟨B,price small (crossings t) hb,?_⟩
  intro x hx
  have ht := term x hx
  obtain ⟨W,hw,hg⟩ := h x (mem_filter.mp hx).2
    (fun h => ht.unit (Nat.mod_eq_zero_of_dvd h)) ht.odd.pos
  refine ⟨W,hw,?_⟩
  intro w hi
  obtain ⟨ha,hm,hk,hl,hu⟩ := hg _ hi
  refine ⟨ha,hm,hk,hl.trans ?_,hu⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by decide : 287≤292)) (by positivity))
    (bwt_pos _).le

private theorem pack {good : ℕ → Prop} {S : Finset ℕ}
    (hsource : ∀ x ∈ S, 2^14233 ≤ x ∧ x < 2^14233 * 2^41 ∧ Odd x ∧
      ∃ i ≤ 130517, collatzAccel^[i] x = 1) (hs : LastHigh S 14233)
    (hm : 1 ≤ (2:ℚ)^771*mass S)
    (hg : ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19797 6881 20410 292 55)
    (hc : Long.Suffixes p E good)
    (hv : Calendar.Sooner.TerminalVisits good (63441+p) (63832+p) 15499) :
    ∃ d : Inputs 771 14233 130517 19797 (16916+p) 7412 (63441+p)
      (63832+p) (17757+p) 15499 120 470000 (3^8972), LastHigh d.S 14233 := by
  have hband (x : ℕ) (hx : x ∈ S) : RidgeCount.Band x := by
    obtain ⟨ha,hb,ho,i,hi,he⟩ := hsource x hx
    exact ⟨ha,hb,ho,i,by omega,he⟩
  obtain ⟨W,q,h⟩ := RidgeCount.assemble hc hband hg
  have hrows : Offers S W q 14233 130517 19797 (16916+p) 7412
      (63441+p) (63832+p) (17757+p) :=
    ⟨hsource,h.offers.fees,h.offers.last,h.offers.fixed,h.offers.valid,
      h.offers.cap,h.offers.height⟩
  have hn : clean S ∅ (3^8972) = S := by simp [clean]
  have visit : ∀ M, 2^470000 ≤ M → ∀ u ∈ S.sigma W,
      Fourth.Visit 15499 120 M (recv q u) := by
    intro M hM u hu
    exact @hv M (recv q u) (h.passes u hu) (h.offers.height u hu).1 (h.offers.height u hu).2 hM
  let data : Inputs 771 14233 130517 19797 (16916+p) 7412 (63441+p)
      (63832+p) (17757+p) 15499 120 470000 (3^8972) :=
    { S := S, B := ∅, W := W, q := q
      window := fun x hx => ⟨(hsource x hx).1,(hsource x hx).2.1,(hsource x hx).2.2.1⟩
      narrow := by simp
      large := hm
      rows := by rw [hn]; exact hrows
      visits := by rw [hn]; exact visit }
  exact ⟨data,hs⟩

theorem prices (hl : 9304 ≤ p) (hh : p ≤ 27957) :
    Prices 771 14233 130517 19797 (16916+p) 7412 (63441+p) (63832+p)
      15499 120 470000 (3^8972) 14 19 (37618+p+19) := by
  constructor
  · exact DensityCarry.prices.odd
  · exact DensityCarry.prices.small
  · decide
  all_goals omega

theorem count {N : ℕ} (t : Table)
    (comp : ∀ E, Stage.Comparisons (Stage.Target E))
    (introductory : ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧ Stage.fraction 2091 E ≤ beginCap ∧
        Long.Suffixes p E (Calendar.Raised.Pass 0))
    (hl : 9304 ≤ p) (hh : p ≤ 27957) (hn : 4 ≤ N) :
    N ≤ 2^(37618+p) * (clockBand N).card := by
  rcases le_total N (2^470000) with hN|hN
  · refine (initial hn hN).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨E,_,hi,hs⟩ := introductory
  obtain ⟨B,hm,hg⟩ := supply t hi (comp E)
  have hsource (x : ℕ) (hx : x ∈ kept B) :
      2^14233 ≤ x ∧ x < 2^14233 * 2^41 ∧ Odd x ∧
        ∃ i ≤ 130517, collatzAccel^[i] x = 1 := by
    have ht := term x hx
    refine ⟨ht.high,?_,ht.odd,age ht⟩
    rw [← pow_add]
    exact ht.roof_lt
  obtain ⟨v,h⟩ := pack hsource (fun x hx => ((term x hx).clocks small).2) hm hg hs (Clock29.visits hh)
  exact last_after_cut (P:=37618+p) (G:=19) v (prices hl hh) (by omega) h hN

#print axioms available
#print axioms crossings
#print axioms age
#print axioms initial
#print axioms prices
#print axioms count
end CollatzLocal.Narrow.DensityRoute.Port.DeltaClockWide
end
