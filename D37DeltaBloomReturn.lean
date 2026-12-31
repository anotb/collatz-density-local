module
public import D37RidgeCull
public import D37DeltaBloomSurplus

/-! Assemble the weighted inverse words with no preliminary shifts. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.AmberBatch
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Gap
open Source.Contact.Ridge
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option exponentiation.threshold 500000

variable {E S : Finset ℕ} {good : ℕ → Prop} {p expense : ℕ}

def Band (x : ℕ) : Prop :=
  2^14233 ≤ x ∧ x < 2^14233 * 2^41 ∧ Odd x ∧
  ∃ i ≤ 135040, collatzAccel^[i] x = 1

def Admitted (E : Finset ℕ) (x : ℕ) (W : Finset BWord) : Prop :=
  1 ≤ (2:ℚ)^19755 * ∑ w ∈ W, bwt w ∧
  ∀ w ∈ W, BValid (x:ℚ) w ∧ Stage.Target E (clockSrc x w) ∧
    ones w ≤ 6881 ∧ 1 ≤ 2^292 * 3^20410 * bwt w ∧ 3^20410 * bwt w ≤ 2^55

structure Batch (p : ℕ) (good : ℕ → Prop) (S : Finset ℕ) (W : ℕ → Finset BWord)
    (q : ℕ → BWord → BWord) : Prop where
  offers : Offers S W q 14233 135040 19755 (16916+p) 7412 (63441+p) (63832+p) (17757+p)
  blocks : ∀ u ∈ S.sigma W, Long.Fit p (q u.1 u.2)
  native : ∀ u ∈ S.sigma W, recv q u % 3^37 = 231286882018804460
  passes : ∀ u ∈ S.sigma W, good (recv q u % 3^1560)

/-- Choose each suffix at the integer reached by its prefix. -/
theorem assemble (hc : Long.Suffixes p E good)
    (hx : ∀ x ∈ S, Band x)
    (hp : ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19755 6881 20410 292 55) :
    ∃ (W : ℕ → Finset BWord) (q : ℕ → BWord → BWord), Batch p good S W q := by
  classical
  let W : ℕ → Finset BWord := fun x =>
    if h : x ∈ S then Classical.choose (hp x h) else ∅
  have hw : ∀ x ∈ S, Admitted E x (W x) := by
    intro x h
    dsimp only [W]
    rw [dite_eq_left h]
    exact Classical.choose_spec (hp x h)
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
  refine ⟨W,q,?_,fun u h => (hv _ h).1,?_,?_⟩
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
end CollatzLocal.Narrow.DensityRoute.Port.AmberBatch
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.AmberSource
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Source.Contact.River
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2000000
open scoped Classical
noncomputable section

variable {B : Finset ℕ}
open RiverCount (reject kept term single)

theorem rejected (low : Small) (hb : Stage.fraction 8972 B ≤ 851/(1000*2^762)) :
    ∑ x ∈ reject B, ticket x ≤ (2112:ℝ)/10^7 := by
  have he : 3 * (B.card:ℝ) / (2 * 3^8972) ≤ 851 / (1000 * 2^762) := by
    unfold Stage.fraction at hb
    have h := (Rat.cast_le (K:=ℝ)).mpr hb
    push_cast at h
    exact h
  have hf : ∀ x ∈ reject B, x%3^8972 ∈ B := fun _ hx => (mem_filter.mp hx).2
  rw [← sum_fiberwise_of_maps_to (g:=fun x => x%3^8972) hf]
  refine (sum_le_sum (fun r _ => single (B:=B) low r)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he
    (by positivity : (0:ℝ)≤2^753*(126984/10^6))).trans (by norm_num))
  ring

theorem price (low : Small) (hh : 0.0002195 ≤ ∑ y ∈ sources, ticket y)
    (hb : Stage.fraction 8972 B ≤ 851/(1000*2^762)) :
    1 ≤ (2:ℚ)^772*mass (kept B) := by
  have h : (∑ x ∈ reject B, ticket x) + (∑ x ∈ kept B, ticket x) =
      ∑ x ∈ sources, ticket x := sum_filter_add_sum_filter_not sources
        (fun x => x%3^8972 ∈ B) ticket
  have hu : ∑ x ∈ kept B, ticket x ≤ (2:ℝ)^755*1.04*mass (kept B) := by
    rw [mass,Rat.cast_sum,mul_sum]
    apply sum_le_sum
    intro x hx
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    exact ticket_cap (term x hx)
  have hr : 1 ≤ (2:ℝ)^772*mass (kept B) := by linarith only [h,hu,hh,rejected low hb]
  exact_mod_cast hr

#print axioms rejected
#print axioms price
end
end CollatzLocal.Narrow.DensityRoute.Port.AmberSource
end
