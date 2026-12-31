module
public import D37DeltaClockWide
public import D37Clock29Count
public import D37DeltaWinterRebateReady
public import D37SummitOpen
public import D37Meaning
public import D37DeltaWinterRiver
public import D37DeltaWinterFloorCost

/-! Keep the first low contact from the eighteen-trit relay. The earlier
credit certificate and the short clock below 3^23 apply to the same
terminal. Only the source field in the offers needs a smaller age. -/

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.RiverCount
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Gap
open Source.Contact.River


set_option maxHeartbeats 7800000
set_option maxRecDepth 22000
set_option exponentiation.threshold 600000

/-- The supported grid in Grain, without importing the former header. -/
theorem available : ∃ w, Growth.Support w := by
  obtain ⟨w,h⟩ := DeltaClockWide.available
  exact ⟨w,h.low,h.high,h.row⟩

theorem growth : Source.Contact.River.Routed := by
  obtain ⟨w,h⟩ := available
  exact Growth.routes h

theorem crossings (t : Source.Contact.Secondary.Table) : 0.000150 ≤ ∑ y ∈ sources, ticket y :=
  by
    obtain ⟨k,p,h,hμ⟩ := t
    exact production ⟨k,p,⟨h.plain,h.rate,h.discount,h.level,h.periods⟩,hμ⟩ DurCheck.rows.profile growth


theorem small : Small := by
  intro z ho hz
  obtain ⟨i,hi,he⟩ := _root_.CollatzLocal.WinterFloor.low z ho hz
  exact ⟨i,by omega,he⟩

/-- Use the actual relay contact date instead of the weakened old clock. -/
theorem age {x : ℕ} (hx : Terminal x) :
    ∃ i ≤ 112394, collatzAccel^[i] x = 1 := by
  obtain ⟨r,hr,hz,_⟩ := hx.done
  obtain ⟨i,hi,he⟩ := _root_.CollatzLocal.WinterFloor.low _ (Source.odd_iter hx.odd r) hz
  exact ⟨i+r,by omega,by rw [Function.iterate_add_apply,he]⟩

#print axioms crossings
#print axioms age
end CollatzLocal.Narrow.DensityRoute.Port.RiverCount
end

/-! Separate the age of the source, the price of the last visit and the
onset. The count itself needs no interpolation requirement at the onset. -/

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.RiverLink
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Gap
open Source.Contact.River
open RiverCount (kept term price small crossings)
open WinterRebate (beginPrice)

set_option maxHeartbeats 7800000
set_option maxRecDepth 22000
set_option exponentiation.threshold 600000

variable {B E : Finset ℕ} {p : ℕ}

private theorem supply (t : Source.Contact.Secondary.Table) (hi : Stage.fraction 2091 E ≤ beginPrice) :
    ∃ B : Finset ℕ, (1 ≤ (2:ℚ)^771*mass (kept B)) ∧
      ∀ x ∈ kept B, Stage.Reach (Stage.Target E) x 19797 6881 20410 292 55 := by
  obtain ⟨B,hb,h⟩ := WinterRebate.supply hi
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

variable {R J Z L A G : ℕ}

private theorem pack (hr : R ≤ 135040) {good : ℕ → Prop} {S : Finset ℕ}
    (hsource : ∀ x ∈ S, 2^14233 ≤ x ∧ x < 2^14233 * 2^41 ∧ Odd x ∧
      ∃ i ≤ R, collatzAccel^[i] x = 1) (hs : LastHigh S 14233)
    (hm : 1 ≤ (2:ℚ)^771*mass S)
    (hg : ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19797 6881 20410 292 55)
    (hc : Long.Suffixes p E good)
    (hv : ∀ {N t : ℕ}, good (t%3^1560) → 2^(63441+p) ≤ t → t < 2^(63832+p) →
      2^Z ≤ N → Fourth.Visit L J N t) :
    ∃ d : Inputs 771 14233 R 19797 (16916+p) 7412 (63441+p)
      (63832+p) (17757+p) L J Z (3^8972), LastHigh d.S 14233 := by
  have hband (x : ℕ) (hx : x ∈ S) : RidgeCount.Band x := by
    obtain ⟨ha,hb,ho,i,hi,he⟩ := hsource x hx
    exact ⟨ha,hb,ho,i,by omega,he⟩
  obtain ⟨W,q,h⟩ := RidgeCount.assemble hc hband hg
  have hrows : Offers S W q 14233 R 19797 (16916+p) 7412
      (63441+p) (63832+p) (17757+p) :=
    ⟨hsource,h.offers.fees,h.offers.last,h.offers.fixed,h.offers.valid,
      h.offers.cap,h.offers.height⟩
  have hn : clean S ∅ (3^8972) = S := by simp [clean]
  have visit : ∀ M, 2^Z ≤ M → ∀ u ∈ S.sigma W,
      Fourth.Visit L J M (recv q u) := by
    intro M hM u hu
    exact @hv M (recv q u) (h.passes u hu) (h.offers.height u hu).1 (h.offers.height u hu).2 hM
  let data : Inputs 771 14233 R 19797 (16916+p) 7412 (63441+p)
      (63832+p) (17757+p) L J Z (3^8972) :=
    { S := S, B := ∅, W := W, q := q
      window := fun x hx => ⟨(hsource x hx).1,(hsource x hx).2.1,(hsource x hx).2.2.1⟩
      narrow := by simp
      large := hm
      rows := by rw [hn]; exact hrows
      visits := by rw [hn]; exact visit }
  exact ⟨data,hs⟩

@[expose] def Age (R : ℕ) : Prop :=
  ∀ {x : ℕ}, Terminal x → ∃ i ≤ R, collatzAccel^[i] x = 1

@[expose] def Visits (p L J Z : ℕ) : Prop :=
  ∀ {N t : ℕ}, Calendar.Raised.Pass 0 (t%3^1560) → 2^(63441+p) ≤ t → t < 2^(63832+p) →
    2^Z ≤ N → Fourth.Visit L J N t

theorem after {N : ℕ} (t : Source.Contact.Secondary.Table)
    (introductory : ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧ Stage.fraction 2091 E ≤ beginPrice ∧
        Long.Suffixes p E (Calendar.Raised.Pass 0))
    (hr : R ≤ 135040) (age : Age R) (visits : Visits p L J Z)
    (prices : Prices 771 14233 R 19797 (16916+p) 7412 (63441+p) (63832+p)
      L J Z (3^8972) 14 G (A+G))
    (hp : J + 14 + (771+19797+(16916+p)) ≤ A)
    (hN : 2^Z ≤ N) : N ≤ 2^A * (clockBand N).card := by
  obtain ⟨E,_,hi,hs⟩ := introductory
  obtain ⟨B,hm,hg⟩ := supply t hi
  have hsource (x : ℕ) (hx : x ∈ kept B) :
      2^14233 ≤ x ∧ x < 2^14233 * 2^41 ∧ Odd x ∧
        ∃ i ≤ R, collatzAccel^[i] x = 1 := by
    have ht := term x hx
    refine ⟨ht.high,?_,ht.odd,age ht⟩
    rw [← pow_add]
    exact ht.roof_lt
  obtain ⟨v,h⟩ := pack (L:=L) (J:=J) (Z:=Z) hr hsource (fun x hx => ((term x hx).clocks small).2) hm hg hs (@visits)
  exact last_after_cut (P:=A) (G:=G) v prices hp h hN


#print axioms after
end CollatzLocal.Narrow.DensityRoute.Port.RiverLink
end
