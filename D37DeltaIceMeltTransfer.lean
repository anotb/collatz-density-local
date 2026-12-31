module
public import D37DeltaWinterRiverAll
public import D37DeltaIceOffers
public import D37DeltaWeightDirect
public import D37DeltaWeightSource
public import D37DeltaWeightFive
public import D37DeltaIceMeltEntry
public import D37DeltaIceMeltReady

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.MeltTransfer
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Gap
open Source.Contact.River
open RiverCount (kept term small)
open WeightSource (price)
open MeltCredit (beginPrice)

set_option maxHeartbeats 7800000
set_option maxRecDepth 22000
set_option exponentiation.threshold 600000

variable {B E : Finset ℕ} {p fee : ℕ}

theorem crossings (t : Source.Contact.Secondary.Table) : 0.0002195 ≤ ∑ y ∈ sources, ticket y :=
  by
    obtain ⟨k,p,h,hμ⟩ := t
    exact bounty ⟨k,p,⟨h.plain,h.rate,h.discount,h.level,h.periods⟩,hμ⟩ DurCheck.rows.profile RiverCount.growth


@[expose] def Price (fee : ℕ) : Prop :=
  ∀ {A : Finset ℕ}, Stage.fraction 2091 A ≤ beginPrice →
    ∃ B : Finset ℕ, Stage.fraction 8972 B ≤ 829/(1000*2^762) ∧
      Stage.Physical.Clock.Shift.Gate.Code.Afford (Stage.Target A) B 8972 fee 6881 20410 287 55

private theorem supply (paid : Price fee) (t : Source.Contact.Secondary.Table) (hi : Stage.fraction 2091 E ≤ beginPrice) :
    ∃ B : Finset ℕ, (5 ≤ 6*(2:ℚ)^771*mass (kept B)) ∧
      ∀ x ∈ kept B, Stage.Physical.Clock.Shift.Gate.Code.Coded (Stage.Target E) x fee 6881 20410 292 55 := by
  obtain ⟨B,hb,h⟩ := paid hi
  refine ⟨B,price small (crossings t) hb,?_⟩
  intro x hx
  have ht := term x hx
  obtain ⟨W,hw,fr,hg⟩ := h x (mem_filter.mp hx).2
    (fun h => ht.unit (Nat.mod_eq_zero_of_dvd h)) ht.odd.pos
  refine ⟨W,hw,fr,?_⟩
  intro w hi
  obtain ⟨ha,hm,hk,hl,hu⟩ := hg _ hi
  refine ⟨ha,hm,hk,hl.trans ?_,hu⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by decide : 287≤292)) (by positivity))
    (bwt_pos _).le

variable {R J Z L A G : ℕ}

private theorem pack (hr : R ≤ 135040) {good : ℕ → Prop} {S : Finset ℕ}
    (hsource : ∀ x ∈ S, 2^14233 ≤ x ∧ x < 2^14233 * 2^41 ∧ Odd x ∧
      ∃ i ≤ R, collatzAccel^[i] x = 1)
    (hg : ∀ x ∈ S, Stage.Physical.Clock.Shift.Gate.Code.Coded (Stage.Target E) x fee 6881 20410 292 55)
    (hc : Long.Suffixes p E good)
    (hv : ∀ {N t : ℕ}, good (t%3^1560) → 2^(63441+p) ≤ t → t < 2^(63832+p) →
      2^Z ≤ N → Fourth.Visit L J N t) :
    ∃ (W : ℕ → Finset BWord) (q : ℕ → BWord → BWord),
      Offers S W q 14233 R fee (16916+p) 7412 (63441+p) (63832+p) (17757+p) ∧
      CodedAt S W ∧ ∀ M, 2^Z ≤ M → ∀ u ∈ S.sigma W, Fourth.Visit L J M (recv q u) := by
  have hband (x : ℕ) (hx : x ∈ S) : FinalBatch.Band x := by
    obtain ⟨ha,hb,ho,i,hi,he⟩ := hsource x hx
    exact ⟨ha,hb,ho,i,by omega,he⟩
  obtain ⟨W,q,h,free⟩ := IceOffers.assemble hc hband hg
  have hrows : Offers S W q 14233 R fee (16916+p) 7412
      (63441+p) (63832+p) (17757+p) :=
    ⟨hsource,h.offers.fees,h.offers.last,h.offers.fixed,h.offers.valid,
      h.offers.cap,h.offers.height⟩
  have visit : ∀ M, 2^Z ≤ M → ∀ u ∈ S.sigma W,
      Fourth.Visit L J M (recv q u) := by
    intro M hM u hu
    exact @hv M (recv q u) (h.passes u hu) (h.offers.height u hu).1 (h.offers.height u hu).2 hM
  exact ⟨W,q,hrows,free,visit⟩

@[expose] def Age (R : ℕ) : Prop :=
  ∀ {x : ℕ}, Terminal x → ∃ i ≤ R, collatzAccel^[i] x = 1

@[expose] def Visits (p L J Z : ℕ) : Prop :=
  ∀ {N t : ℕ}, Calendar.Raised.Pass 0 (t%3^1560) → 2^(63441+p) ≤ t → t < 2^(63832+p) →
    2^Z ≤ N → Fourth.Visit L J N t

theorem after {N : ℕ} (paid : Price fee) (t : Source.Contact.Secondary.Table)
    (introductory : ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧ Stage.fraction 2091 E ≤ beginPrice ∧
        Long.Suffixes p E (Calendar.Raised.Pass 0))
    (hr : R ≤ 135040) (age : Age R) (visits : Visits p L J Z)
    (cut : 63832+p+2 ≤ Z)
    (clock : 100000000 * L + 41503751 * (R+7412) ≤ 100000000*(63441+p)+50000000)
    (hp : J + 0 + (771+fee+(16916+p)) ≤ A)
    (hN : 2^Z ≤ N) : N ≤ 2^A * (clockBand N).card := by
  obtain ⟨E,_,hi,hs⟩ := introductory
  obtain ⟨B,hm,hg⟩ := supply paid t hi
  have hsource (x : ℕ) (hx : x ∈ kept B) :
      2^14233 ≤ x ∧ x < 2^14233 * 2^41 ∧ Odd x ∧
        ∃ i ≤ R, collatzAccel^[i] x = 1 := by
    have ht := term x hx
    refine ⟨ht.high,?_,ht.odd,age ht⟩
    rw [← pow_add]
    exact ht.roof_lt
  obtain ⟨W,q,ho,free,v⟩ := pack (L:=L) (J:=J) (Z:=Z) hr hsource
    hg hs (@visits)
  exact direct_count ho (by omega) cut clock hp hm free
    (fun x hx => ((term x hx).clocks small).2) hN (v N hN)

theorem charges : Price 19534 := by
  intro A hi
  exact IceMeltPrice.supply hi

#print axioms charges
#print axioms after
end CollatzLocal.Narrow.DensityRoute.Port.MeltTransfer
end
