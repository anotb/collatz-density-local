module
public import D37Scale

/-! Assemble a family of weighted inverse words at each retained source. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port

open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Gap

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {E S : Finset ℕ} {good : ℕ → Prop} {x : ℕ}

def TerminalWord (good : ℕ → Prop) (y : ℕ) (v : BWord) : Prop :=
  LayoutBlocks v ∧ BValid (y:ℚ) v ∧
  clockSrc y v % 3^37 = 231286882018804460 ∧ good (clockSrc y v % 3^1560)

def Suffixes (E : Finset ℕ) (good : ℕ → Prop) : Prop :=
  ∀ y, Stage.Target E y → ∃ v, TerminalWord good y v

def Prefixes (E : Finset ℕ) (x : ℕ) (W : Finset BWord) : Prop :=
  1 ≤ (2:ℚ)^19802 * ∑ w ∈ W, bwt w ∧
  ∀ w ∈ W, BValid (x:ℚ) w ∧ Stage.Target E (clockSrc x w) ∧
    ones w ≤ 6881 ∧ 1 ≤ 2^292 * 3^20410 * bwt w ∧ 3^20410 * bwt w ≤ 2^55

def InBand (x : ℕ) : Prop :=
  2^14233 ≤ x ∧ x < 2^14233 * 2^41 ∧ Odd x ∧
  ∃ i ≤ 135920, collatzAccel^[i] x = 1

structure Complete (good : ℕ → Prop) (S : Finset ℕ) (W : ℕ → Finset BWord)
    (q : ℕ → BWord → BWord) : Prop where
  offers : Offers S W q 14233 135920 19802 16916 7412 63441 63832 17757
  blocks : ∀ u ∈ S.sigma W, LayoutBlocks (q u.1 u.2)
  native : ∀ u ∈ S.sigma W, recv q u % 3^37 = 231286882018804460
  passes : ∀ u ∈ S.sigma W, good (recv q u % 3^1560)

/-- Choose each suffix at the integer reached by its prefix. -/
theorem assemble (hc : Suffixes E good)
    (hx : ∀ x ∈ S, InBand x)
    (hp : ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19802 6881 20410 292 55) :
    ∃ (W : ℕ → Finset BWord) (q : ℕ → BWord → BWord), Complete good S W q := by
  classical
  let W : ℕ → Finset BWord := fun x =>
    if h : x ∈ S then Classical.choose (hp x h) else ∅
  have hw : ∀ x ∈ S, Prefixes E x (W x) := by
    intro x h
    dsimp only [W]
    rw [dite_eq_left h]
    exact Classical.choose_spec (hp x h)
  let q : ℕ → BWord → BWord := fun x u =>
    Classical.epsilon (TerminalWord good (clockSrc x u))
  have hv : ∀ u ∈ S.sigma W, TerminalWord good (clockSrc u.1 u.2) (q u.1 u.2) := by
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
    exact (hv _ h).1.shape.cap ((hw _ hs).2 _ hu).2.2.1
  refine ⟨W,q,?_,fun u h => (hv _ h).1,?_,?_⟩
  · refine ⟨hx,fun x h => (hw _ h).1,fun u h => (hv _ h).1.shape.price,
      fun u h => (hv _ h).1.shape.1,fun u h => (he _ h).1,cap,?_⟩
    intro u h
    obtain ⟨hs,hu⟩ := mem_sigma.mp h
    obtain ⟨_,_,_,hl,hg⟩ := (hw _ hs).2 _ hu
    exact band_of_scale (he _ h).1 (hx _ hs).1 (hx _ hs).2.1 (cap _ h)
      (scale_lower (hv _ h).1.shape hl) (scale_upper (hv _ h).1.shape hg)
  · intro u h
    rw [(he _ h).2]
    exact (hv _ h).2.2.1
  · intro u h
    rw [(he _ h).2]
    exact (hv _ h).2.2.2

#print axioms assemble

end CollatzLocal.Narrow.DensityRoute.Port
end
