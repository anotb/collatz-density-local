module
public import D37RidgeCull
public import D37DeltaBloomPack
public import D37DeltaPathPrice
public import D37DeltaPathUnit

/-! Assemble the weighted inverse words with no preliminary shifts. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.IceOffers
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Gap
open Source.Contact.Ridge
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option exponentiation.threshold 500000

variable {E S : Finset ℕ} {good : ℕ → Prop} {p expense fee : ℕ}

open FinalBatch (Band)

def Admitted (fee : ℕ) (E : Finset ℕ) (x : ℕ) (W : Finset BWord) : Prop :=
  1 ≤ (2:ℚ)^fee * ∑ w ∈ W, bwt w ∧
  ∀ w ∈ W, BValid (x:ℚ) w ∧ Stage.Target E (clockSrc x w) ∧
    ones w ≤ 6881 ∧ 1 ≤ 2^292 * 3^20410 * bwt w ∧ 3^20410 * bwt w ≤ 2^55

structure Batch (fee p : ℕ) (good : ℕ → Prop) (S : Finset ℕ) (W : ℕ → Finset BWord)
    (q : ℕ → BWord → BWord) : Prop where
  offers : Offers S W q 14233 135040 fee (16916+p) 7412 (63441+p) (63832+p) (17757+p)
  blocks : ∀ u ∈ S.sigma W, Long.Fit p (q u.1 u.2)
  native : ∀ u ∈ S.sigma W, recv q u % 3^37 = 231286882018804460
  passes : ∀ u ∈ S.sigma W, good (recv q u % 3^1560)



/-- Choose each suffix at the integer reached by its prefix. -/
theorem assemble (hc : Long.Suffixes p E good)
    (hx : ∀ x ∈ S, Band x)
    (hp : ∀ x ∈ S, Stage.Physical.Clock.Shift.Gate.Code.Coded (Stage.Target E) x fee 6881 20410 292 55) :
    ∃ (W : ℕ → Finset BWord) (q : ℕ → BWord → BWord), Batch fee p good S W q ∧ CodedAt S W := by
  classical
  let W : ℕ → Finset BWord := fun x =>
    if h : x ∈ S then Classical.choose (hp x h) else ∅
  have hw : ∀ x ∈ S, Admitted fee E x (W x) := by
    intro x h
    dsimp only [W]
    rw [dite_eq_left h]
    have g := Classical.choose_spec (hp x h)
    exact ⟨g.1,g.2.2⟩
  let q : ℕ → BWord → BWord := fun x u =>
    Classical.epsilon (Long.TerminalWord p good (clockSrc x u))
  have hv : ∀ u ∈ S.sigma W, Long.TerminalWord p good (clockSrc u.1 u.2) (q u.1 u.2) := by
    intro u h
    obtain ⟨hs,hu⟩ := mem_sigma.mp h
    exact Classical.epsilon_spec (hc _ ((hw _ hs).2 _ hu).2.1)
  have he : ∀ u ∈ S.sigma W, BValid (u.1:ℚ) (word q u) ∧
      recv q u = clockSrc (clockSrc u.1 u.2) (q u.1 u.2) := by
    intro u h
    obtain ⟨hs,hu⟩ := mem_sigma.mp h
    exact extend_word (hx _ hs).2.2.1.pos ((hw _ hs).2 _ hu).1 (hv _ h).2.1
  have cap : ∀ u ∈ S.sigma W, ones (word q u) ≤ 7412 := by
    intro u h
    obtain ⟨hs,hu⟩ := mem_sigma.mp h
    exact (hv _ h).1.cap ((hw _ hs).2 _ hu).2.2.1
  have free : CodedAt S W := by
    intro x hx
    dsimp only [W]
    rw [dite_eq_left hx]
    exact (Classical.choose_spec (hp x hx)).2.1
  refine ⟨W,q,⟨?_,fun u h => (hv _ h).1,?_,?_⟩,free⟩
  · refine ⟨hx,fun x h => (hw _ h).1,fun u h => (hv _ h).1.price,
      fun u h => (hv _ h).1.1,fun u h => (he _ h).1,cap,?_⟩
    intro u h
    obtain ⟨hs,hu⟩ := mem_sigma.mp h
    obtain ⟨_,_,_,hl,hg⟩ := (hw _ hs).2 _ hu
    exact Long.band_of_scale (he _ h).1 (hx _ hs).1 (hx _ hs).2.1 (cap _ h)
      (Long.scale_lower (hv _ h).1 hl) (Long.scale_upper (hv _ h).1 hg)
  · intro u h
    rw [(he _ h).2]
    exact (hv _ h).2.2.1
  · intro u h
    rw [(he _ h).2]
    exact (hv _ h).2.2.2

#print axioms assemble
end CollatzLocal.Narrow.DensityRoute.Port.IceOffers
end

