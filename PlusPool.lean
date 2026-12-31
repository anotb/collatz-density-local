module

public import PlusCount
public import RenewPool
import all RenewPool
import Level.Five.GateCeiling

/-!
# Charging a disjoint pool at any height

A return-time estimate on each fibre is discarded after proving that
it lies in the right band. Incomparability is enough. There is no
upper bound on b in the mass estimate. The only cutoff for merging
comes from the finite estimate and the scale needed by each fibre.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Finset Five Rise CollatzPosDens.Level.FixedTime
open Renew (Routes Reaches Visits in_band mass sums AllCutoffs)

set_option exponentiation.threshold 700000
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {A : Finset ℕ} {b N k : ℕ} {t : ℕ → ℕ}

theorem mass_bound (hs : Routes b A t)
    (hn : 2^(b+141000) ≤ N) :
    6 * (N:ℚ) * mass A t ≤ 5 * 2^120 * (clockBand N).card := by
  classical
  have hd : Third.Within 20999 b (341503751*b+316015004) := by
    have : 341503751*b+316015004 < 2^(341503751*b+316015004) := Nat.lt_two_pow_self
    unfold Third.Within
    omega
  choose! U hu using fun y hy => Pool.fibres (hs.paid y hy) hd hn
  have visit {x y : ℕ} (hy : y ∈ A) (hx : x ∈ U y) : Visits x (oddPart (t y)) := by
    obtain ⟨_,_,hs',hv,_⟩ := hu y hy
    obtain ⟨i,hi⟩ := hv x hx
    have ho := (mem_filter.mp (hs' hx)).2.2.1
    obtain ⟨_,j,hj⟩ := Ceiling.normal ho i
    rw [hi] at hj
    exact ⟨j,hj⟩
  have dis : Set.PairwiseDisjoint (A : Set ℕ) U := by
    intro y hy z hz ne
    refine disjoint_left.mpr fun x hx h'x => ne ?_
    exact hs.unique y hy z hz x (in_band ((hu y hy).2.2.1 hx)) (visit hy hx) (visit hz h'x)
  have sub : A.biUnion U ⊆ clockBand N := by
    intro x hx
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp hx
    exact (hu y hy).2.2.1 h
  have hsum : ∑ y ∈ A, (U y).card ≤ (clockBand N).card := by
    rw [← card_biUnion dis]
    exact card_le_card sub
  refine (sums (U:=U) hs (fun y hy => (hu y hy).1)).trans ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by positivity)

/-- Receivers at unrelated heights can be combined at their own prices. -/
theorem Certificate.of_mass (law : Certificate nine 206) (hs : Routes b A t) (hb : b ≤ 514144)
    (hp : 5 ≤ 6 * (2^65416 : ℚ) * mass A t) : AllCutoffs := by
  intro N
  apply law.merge (B:=655144) (by decide)
  intro hn
  have hm := mass_bound hs ((Nat.pow_le_pow_right (by decide) (by omega : b+141000 ≤ 655144)).trans hn)
  exact Pool.bound (D:=0) (J:=120) (by simpa only [pow_zero,one_mul] using hm) hp (by decide)

theorem Certificate.of_size (law : Certificate nine 206) (hs : Routes b A t) (hb : b ≤ 514144)
    (hk : 2^k ≤ A.card) (hp : b ≤ 65416+k) : AllCutoffs := by
  have hn : (A.card:ℚ) ≤ 2^b * mass A t := by
    unfold mass
    rw [mul_sum]
    calc
      _ = ∑ _y ∈ A, (1 : ℚ) := by rw [sum_const,nsmul_eq_mul,mul_one]
      _ ≤ _ := by
        refine sum_le_sum fun y hy => ?_
        rw [← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast hs.pos y hy : (0:ℚ)<t y),one_mul]
        exact_mod_cast (hs.paid y hy).1.1.le
  have hm : 0 ≤ mass A t := by unfold mass; positivity
  apply law.of_mass hs hb
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^k)
  have h₁ : (2:ℚ)^k ≤ 2^b * mass A t :=
    (show (2:ℚ)^k ≤ A.card by exact_mod_cast hk).trans hn
  calc
    _ ≤ 2^k * (6:ℚ) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ ≤ 2^b * mass A t * 6 := mul_le_mul_of_nonneg_right h₁ (by norm_num)
    _ ≤ 2^(65416+k) * mass A t * 6 := by gcongr; norm_num
    _ = _ := by rw [pow_add]; ring


#print axioms mass_bound
#print axioms Certificate.of_mass
#print axioms Certificate.of_size
end CollatzLocal.Narrow.RangePlus
end
