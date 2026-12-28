module
public import D37RidgeCull

/-! Assemble the weighted inverse words with no preliminary shifts. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.RidgeCount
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
  1 ≤ (2:ℚ)^19797 * ∑ w ∈ W, bwt w ∧
  ∀ w ∈ W, BValid (x:ℚ) w ∧ Stage.Target E (clockSrc x w) ∧
    ones w ≤ 6881 ∧ 1 ≤ 2^292 * 3^20410 * bwt w ∧ 3^20410 * bwt w ≤ 2^55

structure Batch (p : ℕ) (good : ℕ → Prop) (S : Finset ℕ) (W : ℕ → Finset BWord)
    (q : ℕ → BWord → BWord) : Prop where
  offers : Offers S W q 14233 135040 19797 (16916+p) 7412 (63441+p) (63832+p) (17757+p)
  blocks : ∀ u ∈ S.sigma W, Long.Fit p (q u.1 u.2)
  native : ∀ u ∈ S.sigma W, recv q u % 3^37 = 231286882018804460
  passes : ∀ u ∈ S.sigma W, good (recv q u % 3^1560)

/-- Choose each suffix at the integer reached by its prefix. -/
theorem assemble (hc : Long.Suffixes p E good)
    (hx : ∀ x ∈ S, Band x)
    (hp : ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19797 6881 20410 292 55) :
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

open RelayCount (beginCap five)
variable {B : Finset ℕ}

theorem last (hl : Small) : LastHigh (kept B) 14233 :=
  fun x hx => ((term x hx).clocks hl).2

theorem supply (hl : Small) (hh : 0.000342 ≤ ∑ y ∈ sources, ticket y)
    (hi : Stage.fraction 2091 E ≤ beginCap) (hs : Stage.Comparisons (Stage.Target E)) :
    ∃ B : Finset ℕ, (1 ≤ (2:ℚ)^771*mass (kept B)) ∧ (∀ x ∈ kept B, Band x) ∧
      ∀ x ∈ kept B, Stage.Reach (Stage.Target E) x 19797 6881 20410 292 55 := by
  obtain ⟨B,hb,h⟩ := five hi hs
  refine ⟨B,price hl hh hb,?_,?_⟩
  · intro x hx
    have ht := term x hx
    refine ⟨ht.high,?_,ht.odd,(ht.clocks hl).1⟩
    rw [← pow_add]
    exact ht.roof_lt
  · intro x hx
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

theorem pack (hs : LastHigh S 14233)
    (hm : 1 ≤ (2:ℚ)^771*mass S)
    (ha : ∀ x ∈ S, Band x)
    (hg : ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19797 6881 20410 292 55)
    (hc : Long.Suffixes p E good) (hv : TerminalVisits good (63441+p) (63832+p) expense) :
    ∃ d : Inputs 771 14233 135040 19797 (16916+p) 7412 (63441+p)
      (63832+p) (17757+p) expense 120 300000 (3^8972), LastHigh d.S 14233 := by
  obtain ⟨W,q,h⟩ := RidgeCount.assemble hc ha hg
  have hn : clean S ∅ (3^8972) = S := by simp [clean]
  have visit : ∀ M, 2^300000 ≤ M → ∀ u ∈ S.sigma W,
      Fourth.Visit expense 120 M (recv q u) := by
    intro M hM u hu
    exact hv (h.passes u hu) (h.offers.height u hu).1 (h.offers.height u hu).2 hM
  let data : Inputs 771 14233 135040 19797 (16916+p) 7412 (63441+p)
      (63832+p) (17757+p) expense 120 300000 (3^8972) :=
    { S := S, B := ∅, W := W, q := q
      window := fun x hx => ⟨(ha x hx).1,(ha x hx).2.1,(ha x hx).2.2.1⟩
      narrow := by simp
      large := hm
      rows := by rw [hn]; exact h.offers
      visits := by rw [hn]; exact visit }
  exact ⟨data,hs⟩

#print axioms last
#print axioms supply
#print axioms pack
end CollatzLocal.Narrow.DensityRoute.Port.RidgeCount
end
