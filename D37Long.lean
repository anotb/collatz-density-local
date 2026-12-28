module
public import D37LongScale
public import D37Join

/-! Assemble a family of weighted inverse words at each retained source. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Long

open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Gap

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {E S : Finset ℕ} {good : ℕ → Prop} {x p expense : ℕ}

def TerminalWord (p : ℕ) (good : ℕ → Prop) (y : ℕ) (v : BWord) : Prop :=
  Fit p v ∧ BValid (y:ℚ) v ∧
  clockSrc y v % 3^37 = 231286882018804460 ∧ good (clockSrc y v % 3^1560)

def Suffixes (p : ℕ) (E : Finset ℕ) (good : ℕ → Prop) : Prop :=
  ∀ y, Stage.Target E y → ∃ v, TerminalWord p good y v

structure Complete (p : ℕ) (good : ℕ → Prop) (S : Finset ℕ) (W : ℕ → Finset BWord)
    (q : ℕ → BWord → BWord) : Prop where
  offers : Offers S W q 14233 135920 19802 (16916+p) 7412 (63441+p) (63832+p) (17757+p)
  blocks : ∀ u ∈ S.sigma W, Fit p (q u.1 u.2)
  native : ∀ u ∈ S.sigma W, recv q u % 3^37 = 231286882018804460
  passes : ∀ u ∈ S.sigma W, good (recv q u % 3^1560)

/-- Choose each suffix at the integer reached by its prefix. -/
theorem assemble (hc : Suffixes p E good)
    (hx : ∀ x ∈ S, InBand x)
    (hp : ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19802 6881 20410 292 55) :
    ∃ (W : ℕ → Finset BWord) (q : ℕ → BWord → BWord), Complete p good S W q := by
  classical
  let W : ℕ → Finset BWord := fun x =>
    if h : x ∈ S then Classical.choose (hp x h) else ∅
  have hw : ∀ x ∈ S, Prefixes E x (W x) := by
    intro x h
    dsimp only [W]
    rw [dite_eq_left h]
    exact Classical.choose_spec (hp x h)
  let q : ℕ → BWord → BWord := fun x u =>
    Classical.epsilon (TerminalWord p good (clockSrc x u))
  have hv : ∀ u ∈ S.sigma W, TerminalWord p good (clockSrc u.1 u.2) (q u.1 u.2) := by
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
  refine ⟨W,q,?_,fun u h => (hv _ h).1,?_,?_⟩
  · refine ⟨hx,fun x h => (hw _ h).1,fun u h => (hv _ h).1.price,
      fun u h => (hv _ h).1.1,fun u h => (he _ h).1,cap,?_⟩
    intro u h
    obtain ⟨hs,hu⟩ := mem_sigma.mp h
    obtain ⟨_,_,_,hl,hg⟩ := (hw _ hs).2 _ hu
    exact band_of_scale (he _ h).1 (hx _ hs).1 (hx _ hs).2.1 (cap _ h)
      (scale_lower (hv _ h).1 hl) (scale_upper (hv _ h).1 hg)
  · intro u h
    rw [(he _ h).2]
    exact (hv _ h).2.2.1
  · intro u h
    rw [(he _ h).2]
    exact (hv _ h).2.2.2

#print axioms assemble

theorem prices (hp : p ≤ 27957) (he : expense ≤ 3953+p) :
    Prices 708 14233 135920 19802 (16916+p) 7412 (63441+p) (63832+p)
      expense 120 300000 (3^8972) 14 19 (37579+p) := by
  constructor
  · exact DensityCarry.prices.odd
  · exact DensityCarry.prices.small
  · decide
  all_goals omega

theorem finish {B : Finset ℕ} (hw : Power) (ha : Prune.Supply B S)
    (hg : ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19802 6881 20410 292 55)
    (hc : Suffixes p E good)
    (hv : TerminalVisits good (63441+p) (63832+p) expense)
    (hp : p ≤ 27957) (he : expense ≤ 3953+p) (N : ℕ) :
    ⌊(1/2^(37579+p) : ℚ)*N⌋₊ ≤ (clockBand N).card := by
  obtain ⟨W,q,h⟩ := assemble hc ha.source hg
  have hn : clean S ∅ (3^8972) = S := by simp [clean]
  let d : Inputs 708 14233 135920 19802 (16916+p) 7412 (63441+p)
      (63832+p) (17757+p) expense 120 300000 (3^8972) :=
    { S := S, B := ∅, W := W, q := q
      window := fun x hx => ⟨(ha.source x hx).1,(ha.source x hx).2.1,(ha.source x hx).2.2.1⟩
      narrow := by simp
      large := ha.price
      rows := by rw [hn]; exact h.offers
      visits := by
        rw [hn]
        intro M hM u hu
        exact hv (h.passes u hu) (h.offers.height u hu).1 (h.offers.height u hu).2 hM }
  exact every_cutoff hw d (prices hp he) N

theorem join {X : Finset ℕ} {pay v : ℕ → ℝ} (hw : Power)
    (h : Source.Construction X pay v) (hv : Prune.Envelope X v)
    (hb : Stage.fraction 2091 E ≤ Stage.initialCap)
    (hd : Stage.Comparisons (Stage.Target E)) (hc : Suffixes p E good)
    (ht : TerminalVisits good (63441+p) (63832+p) expense)
    (hp : p ≤ 27957) (he : expense ≤ 3953+p) (N : ℕ) :
    ⌊(1/2^(37579+p) : ℚ)*N⌋₊ ≤ (clockBand N).card := by
  obtain ⟨B,S,hs,hg⟩ := retained (Source.crossings h) hv hb hd
  exact finish hw hs hg hc ht hp he N

#print axioms prices
#print axioms finish
#print axioms join


end CollatzLocal.Narrow.DensityRoute.Port.Long
end
