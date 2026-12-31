module
public import D37GrainResult
public import WideStart18
public import BandScale
import all D37GrainSeal
import all WideCredit

/-!
# A count on the open band from the first nontrivial start

The first eighteen transitions use projected leaf prices evaluated at
the actual integer addresses. The terminal estimate counts two landings
whenever continuation through the next sibling would fail.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide.Start18
open Pack Five CollatzLocal.Narrow.RangePlus.Improve
open CollatzLocal.Narrow.RangePlus.Close

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000

theorem support_at_input : ∃ w : ℕ → ℕ → ℕ,
    (∀ c z : ℕ, c ≤ 13 → w c z ≤ 134217727) ∧
    (∀ c z : ℕ, c ≤ 13 → row rate w c z) ∧ Below input w := by
  have cv (c : ℕ) (hc : c ≤ 9) (h : ℕ) (hh : h < 6561) :
      test 19683 6561 15 rate.a (if c = 0 then 0 else rate.b) (if c = 0 then 0 else rate.d)
        (fullRows c) (fullRows (min 9 (c+2))) (lowRows c) (lowRows (c-1)) h = true := by
    rw [← fast_eq (by decide) (by decide) hh]
    exact coverage c hc h hh
  obtain ⟨lower,rows⟩ := panel (n:=19683) (r:=6561) (k:=15) (C:=9) (p:=rate)
    (u:=fullRows) (s:=lowRows) (by decide) (by decide) (by decide) cv
  let w := fun c => value 19683 (3*6561) (fullRows c)
  have hi (c z : ℕ) (_ : c ≤ 13) : best 9 w c z ≤ 134217727 := by
    obtain ⟨j,_,_,he⟩ := attains 9 w c z
    exact he.trans_le (value_le (by decide : 0 < 19683) _ _ z)
  have hr (c z : ℕ) (_ : c ≤ 13) : row rate (best 9 w) c z :=
    extended (p:=rate) (w:=w) (by decide : 9 ≤ 13) rows c z
  have lo : Below input (best 9 w) := by
    intro c z hc
    have he : lowAt c = lowAt (min 9 c) := by
      rcases le_or_gt c 9 with h | h
      · rw [min_eq_right h]
      rcases show c=10 ∨ c=11 ∨ c=12 ∨ c=13 by omega with rfl | rfl | rfl | rfl <;> rfl
    rw [input,he]
    exact (lower _ z (min_le_left 9 c)).trans
      (accepts 9 w (min_le_left 9 c) (min_le_right 9 c) z)
  exact ⟨best 9 w,hi,hr,lo⟩

theorem entrance : Proof rate 2926652 := by
  obtain ⟨w,hi,hr,lo⟩ := support_at_input
  exact exact_offer (t:=18) (v:=input) (p:=rate) (f:=2926652) hi hr lo checked

theorem plan : Close.Range rate 2926652 333 :=
  ⟨entrance,⟨by decide,by decide +kernel,by decide +kernel⟩,by decide⟩

theorem price : charge 115 127 333 ≤ baseCost 115 127 2926652 * 2^1312 := by decide +kernel

theorem power (N : ℕ) (h : 6 ≤ N) :
    N^115 ≤ 2^1312 * (clockBand N).card^127 := plan.power price N h

theorem count {h k : ℕ} (hl : 3 ≤ h) (hk : 1312+127*k ≤ 115*h) :
    2^k ≤ (clockBand (2^h)).card := by
  apply (Nat.pow_le_pow_iff_left (by decide : (127 : ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 1312)
  refine le_trans ?_ (power (2^h)
    ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) hl)))
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem finite_bound {N B P : ℕ} (hn : N ≤ 2^B)
    (hb : 1312+B*12 ≤ 127*P) : ⌊(1/2^P : ℚ)*N⌋₊ ≤ (clockBand N).card :=
  plan.finite_bound (k:=12) (by decide) (by decide) (by omega) hb price hn

theorem finite_k4 (N : ℕ) (h : N ≤ 2^693480) :
    ⌊(1/2^(65536 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card := finite_bound h (by decide)

theorem finite_k3 (N : ℕ) (h : N ≤ 2^2600) :
    ⌊(1/2^(256 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card := finite_bound h (by decide)

theorem larger_k4 (N : ℕ) (h : 10000*N ≤ 10195*2^693480) :
    ⌊(1/2^(65536 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card :=
  plan.scaled (k:=12) (C:=1312) (v:=10000) (z:=10195) (B:=693480)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h

theorem larger_k3 (N : ℕ) (h : 10000*N ≤ 10195*2^2600) :
    ⌊(1/2^(256 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card :=
  plan.scaled (k:=12) (C:=1312) (v:=10000) (z:=10195) (B:=2600)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h

theorem of_mass {b : ℕ} {A : Finset ℕ} {t : ℕ → ℕ} (hs : Renew.Routes b A t)
    (hb : b ≤ 552480) (hp : 5 ≤ 6*(2^65416 : ℚ)*Renew.mass A t) :
    Renew.AllCutoffs :=
  plan.of_mass (k:=12) (B:=693480) (C:=1312) (by decide) (by decide)
    (by decide) price hs (by omega) hp

#print axioms support_at_input
#print axioms entrance
#print axioms plan
#print axioms price
#print axioms power
#print axioms count
#print axioms finite_bound
#print axioms finite_k4
#print axioms finite_k3
#print axioms larger_k4
#print axioms larger_k3
#print axioms of_mass
end CollatzLocal.Narrow.RangePlus.Wide.Start18
end
