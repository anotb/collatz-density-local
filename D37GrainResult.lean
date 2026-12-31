module

public import D37GrainSeal
public import WideMix
public import PlusFine
public import PlusRotations
public import PlusGlobal

/-!
# The eighteen-trit finite bounds

This derivation uses the smaller credit cap lifted by a pointwise maximum.
The arithmetic score and late-density implications are separate from the
unconditional finite estimates and timely receiver counts.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

open Finset Five CollatzPosDens.Level.FixedTime
open Renew (AllCutoffs)
open Renew.Fast (hits siblings hits_subset)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000

theorem law : Law rate 59 2520 := ⟨verified,cost⟩

theorem power (N : ℕ) (h : 2^18 ≤ N) :
    N^115 ≤ 2^2520 * (clockBand N).card^127 := law.power N h

theorem count {h k : ℕ} (hl : 18 ≤ h) (hk : 2520+127*k ≤ 115*h) :
    2^k ≤ (clockBand (2^h)).card := law.count (by decide) hl hk

theorem finite_bound {N B P : ℕ} (hn : N ≤ 2^B) (hb : B*12+2520 ≤ 127*P) :
    ⌊(1/2^P : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  law.finite_bound (k:=12) (by decide) (by decide) (by omega) hb hn

theorem finite_k4 (N : ℕ) (h : N ≤ 2^693379) :
    ⌊(1/2^(65536 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  finite_bound h (by decide)

theorem finite_k3 (N : ℕ) (h : N ≤ 2^2499) :
    ⌊(1/2^(256 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  finite_bound h (by decide)

theorem larger_k4 (N : ℕ) (h : 10000*N ≤ 12727*2^693379) :
    ⌊(1/2^(65536 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  verified.scaled_range (k:=12) (C:=2524) (v:=10000) (z:=12727) (B:=693379)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h

theorem larger_k3 (N : ℕ) (h : 10000*N ≤ 12727*2^2499) :
    ⌊(1/2^(256 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  verified.scaled_range (k:=12) (C:=2524) (v:=10000) (z:=12727) (B:=2499)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h

theorem k4_of_large (late : ∀ N, 2^693379 ≤ N → N ≤ 2^65536 * (clockBand N).card) :
    AllCutoffs := fun N =>
  law.merge (k:=12) (B:=693379) (by decide) (by decide) (by decide) (by decide) (late N)

theorem of_mass {b : ℕ} {A : Finset ℕ} {t : ℕ → ℕ} (hs : Renew.Routes b A t)
    (hb : b ≤ 552379) (hp : 5 ≤ 6 * (2^65416 : ℚ) * Renew.mass A t) :
    AllCutoffs := law.of_mass (k:=12) (B:=693379) (by decide) (by decide) (by decide)
      hs (by omega) hp

theorem of_size {b j : ℕ} {A : Finset ℕ} {t : ℕ → ℕ} (hs : Renew.Routes b A t)
    (hb : b ≤ 552379) (hk : 2^j ≤ A.card) (hp : b ≤ 65416+j) :
    AllCutoffs := law.of_size (k:=12) (B:=693379) (by decide) (by decide) (by decide)
      hs (by omega) hk hp

theorem of_rotations {A T : Finset ℕ} {h root a d I : ℕ}
    (ha : Renew.Cut (Receiver h) root A) (hh : 10 ≤ h)
    (hf : 41503751*d ≤ 100000000*a) (hi : 0 < I) (hb : h+a+I ≤ 552379)
    (hs : ∀ z ∈ T, 2^(h+a) ≤ z ∧ z < 2^(h+a+I) ∧ Fourth.Joint.Full z ∧
      ∃ y ∈ A, Renew.Enters d (oddPart z) y)
    (hp : 5 * rotationCost I ≤ 6 * (2^65416 : ℚ) * Rise.Pool.mass T) : AllCutoffs := by
  obtain ⟨t,ht,price⟩ := price_rotations ha hh hf hi hs hp
  exact of_mass ht hb price

theorem population_any {h k : ℕ} (hl : 38446 ≤ h)
    (hk : 517537+230*Stretch.extra h+127*k ≤ 115*h+127*((8*Stretch.extra h+2)/5)) :
    ∃ A, Renew.Cut (Receiver h) 5 A ∧ 2^k ≤ A.card := by
  apply Stretch.all_scales supported (by decide) (by decide) entrance
  · unfold Stretch.extra
    omega
  · unfold Stretch.seeds
    unfold Stretch.extra at hk ⊢
    omega

theorem population_slope {h k : ℕ} (hl : 38446 ≤ h)
    (hk : 1200000*(517602+127*k) ≤ 137999999*h) :
    ∃ A, Renew.Cut (Receiver h) 5 A ∧ 2^k ≤ A.card := by
  apply population_any hl
  have hs : 33400000*Stretch.extra h ≤ h+16648599 := by unfold Stretch.extra; omega
  have hp : 1200000*(27*Stretch.extra h) ≤ h+1200000*14 := by omega
  have hm : 230*Stretch.extra h ≤ 127*((8*Stretch.extra h+2)/5)+27*Stretch.extra h+51 := by omega
  omega

theorem population {h k : ℕ} (hl : 38446 ≤ h) (hh : h ≤ 16751400)
    (hk : 517537 + 127*k ≤ 115*h) :
    ∃ A, Renew.Cut (Receiver h) 5 A ∧ 2^k ≤ A.card := by
  apply population_any hl
  rw [show Stretch.extra h = 0 by unfold Stretch.extra; omega]
  omega

theorem receivers65416 :
    ∃ A, Renew.Cut (Receiver 65414) 5 A ∧ 2^55158 ≤ A.card ∧
      ((hits A 0).Nonempty → AllCutoffs) := by
  obtain ⟨A,ha,hg⟩ := population (h:=65414) (k:=55158) (by decide) (by decide) (by decide)
  refine ⟨A,ha,hg,fun hs => ?_⟩
  exact law.of_siblings (B:=693379) (k:=12) (I:=0) (β:=0)
    (by decide) (by decide) (by decide) ha (by decide) (by decide)
    (card_pos.mpr (hs.mono (hits_subset A 0))) (by decide)

theorem tests65536 :
    ∃ A, Renew.Cut (Receiver 65534) 5 A ∧ 2^55266 ≤ A.card ∧
      (A.card ≤ 2^55146 * (hits A 0).card → AllCutoffs) ∧
      (A.card ≤ 2^50147 * (hits A 4999).card → AllCutoffs) ∧
      (A.card ≤ 2^50147 * (siblings A 4999).card → AllCutoffs) := by
  obtain ⟨A,ha,hg⟩ := population (h:=65534) (k:=55266) (by decide) (by decide) (by decide)
  have one := law.of_fraction (B:=693379) (k:=12) (I:=0) (β:=120) (α:=55146)
    (by decide) (by decide) (by decide) ha (by decide) (by decide) hg (by decide)
  have many := law.of_fraction (B:=693379) (k:=12) (I:=4999) (β:=5119) (α:=50147)
    (by decide) (by decide) (by decide) ha (by decide) (by decide) hg (by decide)
  exact ⟨A,ha,hg,fun h => one (h.trans (Nat.mul_le_mul_left _ (card_le_card (hits_subset ..)))),
    fun h => many (h.trans (Nat.mul_le_mul_left _ (card_le_card (hits_subset ..)))),many⟩

theorem tests514144 :
    ∃ A, Renew.Cut (Receiver 514142) 5 A ∧ 2^461486 ≤ A.card ∧
      (A.card ≤ 2^12758 * (hits A 0).card → AllCutoffs) := by
  obtain ⟨A,ha,hg⟩ := population (h:=514142) (k:=461486) (by decide) (by decide) (by decide)
  have one := law.of_fraction (B:=693379) (k:=12) (I:=0) (β:=448728) (α:=12758)
    (by decide) (by decide) (by decide) ha (by decide) (by decide) hg (by decide)
  exact ⟨A,ha,hg,fun h => one (h.trans (Nat.mul_le_mul_left _ (card_le_card (hits_subset ..))))⟩

theorem tests552379 :
    ∃ A, Renew.Cut (Receiver 552377) 5 A ∧ 2^496108 ≤ A.card ∧
      (A.card ≤ 2^9145 * (hits A 0).card → AllCutoffs) := by
  obtain ⟨A,ha,hg⟩ := population (h:=552377) (k:=496108) (by decide) (by decide) (by decide)
  have one := law.of_fraction (B:=693379) (k:=12) (I:=0) (β:=486963) (α:=9145)
    (by decide) (by decide) (by decide) ha (by decide) (by decide) hg (by decide)
  exact ⟨A,ha,hg,fun h => one (h.trans (Nat.mul_le_mul_left _ (card_le_card (hits_subset ..))))⟩

#print axioms law
#print axioms power
#print axioms count
#print axioms finite_bound
#print axioms finite_k4
#print axioms finite_k3
#print axioms larger_k4
#print axioms larger_k3
#print axioms k4_of_large
#print axioms of_mass
#print axioms of_rotations
#print axioms of_size
#print axioms population
#print axioms population_any
#print axioms population_slope
#print axioms receivers65416
#print axioms tests65536
#print axioms tests514144
#print axioms tests552379
end CollatzLocal.Narrow.RangePlus.Wide
end
