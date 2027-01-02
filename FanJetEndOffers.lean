module
public import FanJetEndBand
public import FanAge
public import D37DeltaPathPrice
public import D37Scale
public import RouteOpen

/-! Attach the short calendar at the endpoint of every afforded prefix. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.JetEnd
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Port

set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
set_option exponentiation.threshold 700000

open Stage.Physical.Clock.Shift.Gate.Code (Afford Coded)

variable {S E bad : Finset ℕ} {B A R F k M U L a b c p : ℕ} {good : ℕ → Prop}

theorem assemble (hB : 5 ≤ B)
    (source : ∀ x ∈ S, 2^(B-2) ≤ x ∧ x < 2^(B+2) ∧ Odd x ∧ x%3 ≠ 0 ∧
      x%3^A ∉ bad ∧ ∃ i ≤ R, collatzAccel^[i] x = 1)
    (paid : Afford (Stage.Target E) bad A F k M U L)
    (suffix : Suffixes c E good)
    (hp : (2:ℕ)^c ≤ 2^p*3^531)
    (hk : k+531 ≤ B-3)
    (lo : (2:ℕ)^(a+L)*3^531 ≤ 2^(B-3+c)*3^M)
    (hi : (2:ℕ)^(B+2+c+U)*3^M ≤ 2^b*3^531) :
    ∃ (W : ℕ → Finset BWord) (q : ℕ → BWord → BWord),
      Offers S W q (B-2) R F p (k+531) a b c ∧ CodedAt S W ∧
        ∀ u ∈ S.sigma W, good (recv q u % 3^1560) := by
  classical
  have hpC : ∀ x ∈ S, Coded (Stage.Target E) x F k M U L := by
    intro x hx
    obtain ⟨_,_,ho,hu,he,_⟩ := source x hx
    exact paid x he (fun h => hu (Nat.mod_eq_zero_of_dvd h)) ho.pos
  let W : ℕ → Finset BWord := fun x => if h : x ∈ S then Classical.choose (hpC x h) else ∅
  have hw : ∀ x ∈ S, 1 ≤ (2:ℚ)^F * ∑ w ∈ W x, bwt w ∧ Stage.Free (W x) ∧
      ∀ w ∈ W x, Stage.Fits (Stage.Target E) x k M U L w := by
    intro x hx
    dsimp only [W]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (hpC x hx)
  let q : ℕ → BWord → BWord := fun x u =>
    Classical.epsilon (TerminalWord c good (clockSrc x u))
  have hv : ∀ u ∈ S.sigma W, TerminalWord c good (clockSrc u.1 u.2) (q u.1 u.2) := by
    intro u h
    obtain ⟨hx,hu⟩ := mem_sigma.mp h
    exact Classical.epsilon_spec (suffix _ ((hw _ hx).2.2 _ hu).2.1)
  have he : ∀ u ∈ S.sigma W, BValid (u.1:ℚ) (word q u) ∧
      recv q u = clockSrc (clockSrc u.1 u.2) (q u.1 u.2) := by
    intro u h
    obtain ⟨hx,hu⟩ := mem_sigma.mp h
    exact extend_word (source _ hx).2.2.1.pos ((hw _ hx).2.2 _ hu).1 (hv _ h).2.1
  refine ⟨W,q,?_,fun x hx => (hw x hx).2.1,?_⟩
  · refine ⟨?_,fun x hx => (hw _ hx).1,fun u h => (hv _ h).1.price hp,
        fun u h => (hv _ h).1.1,fun u h => (he _ h).1,?_,?_⟩
    · intro x hx
      obtain ⟨hl,hh,ho,_,_,hr⟩ := source x hx
      refine ⟨hl,hh.trans_le ?_,ho,hr⟩
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro u h
      obtain ⟨hx,hu⟩ := mem_sigma.mp h
      rw [word,ones_append,(hv u h).1.2]
      exact Nat.add_le_add_right ((hw _ hx).2.2 _ hu).2.2.1 _
    · intro u h
      obtain ⟨hx,hu⟩ := mem_sigma.mp h
      obtain ⟨_,_,hc,hl,hh⟩ := (hw _ hx).2.2 _ hu
      exact receiver_band hB (source _ hx).1 (source _ hx).2.1 (he _ h).1 (hv _ h).1
        hc hk hl hh lo hi
  · intro u h
    rw [(he _ h).2]
    exact (hv _ h).2.2.2

#print axioms assemble
end CollatzLocal.Narrow.DensityRoute.JetEnd
end
