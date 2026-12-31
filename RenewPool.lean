module

public import RenewResult
public import Pool
import Level.Five.GateCeiling

/-!
# Pooling an antichain without a charge for times

Choose one timely receiver for each odd part in a cut. An ordinary
visit to this receiver is a visit to its odd part in the accelerated
orbit. Since the receiving stems are disjoint on all paths to one,
the full reciprocal mass can be used with no multiplicity factor.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Finset Five Rise CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 500000
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def AllCutoffs : Prop :=
  ∀ N : ℕ, ⌊(1 / 2^(65536 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card

variable {A : Finset ℕ} {b N k : ℕ} {t : ℕ → ℕ}

def Visits (x y : ℕ) : Prop := ∃ i, collatzAccel^[i] x = y

/-- A general disjoint routing, indexed by arbitrary labels. -/
structure Routes (b : ℕ) (A : Finset ℕ) (t : ℕ → ℕ) : Prop where
  paid : ∀ y ∈ A, Pool.Qualifies b (t y)
  unique : ∀ u ∈ A, ∀ v ∈ A, ∀ x, Reaches x →
    Visits x (oddPart (t u)) → Visits x (oddPart (t v)) → u = v

theorem Visits.stem {x y z : ℕ} (h : Visits x y) (hs : Stem y z) : Stem x z := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,k,hj⟩ := hs
  exact ⟨j+i,k,by rw [Function.iterate_add_apply,hi,hj]⟩

/-- One paid receiver for each stem. The entry times can differ. -/
theorem Apart.routes (ha : Apart A)
    (h : ∀ y ∈ A, Stem (oddPart (t y)) y ∧ Pool.Qualifies b (t y)) :
    Routes b A t :=
  ⟨fun y hy => (h y hy).2, fun u hu v hv _ hx hi hj =>
    ha hu hv hx (hi.stem (h u hu).1) (hj.stem (h v hv).1)⟩

def mass (A : Finset ℕ) (t : ℕ → ℕ) : ℚ := ∑ y ∈ A, (1 : ℚ) / t y

private theorem Routes.pos (hs : Routes b A t) (y : ℕ) (hy : y ∈ A) : 0 < t y := by
  obtain ⟨⟨_,a,_,_,hl,_⟩,_⟩ := hs.paid y hy
  exact (Nat.two_pow_pos a).trans_le hl

private theorem sums {U : ℕ → Finset ℕ} (hs : Routes b A t)
    (hc : ∀ y ∈ A, 6*N ≤ 5*(2^120*t y)*(U y).card) :
    6 * (N:ℚ) * mass A t ≤ 5 * 2^120 * (∑ y ∈ A, (U y).card : ℕ) := by
  unfold mass
  rw [mul_sum,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by exact_mod_cast hs.pos y hy : (0:ℚ) < t y)]
  have h : 6 * (N:ℚ) ≤ 5*(2^120*(t y:ℚ))*(U y).card := by exact_mod_cast hc y hy
  exact h.trans_eq (by ring)

theorem Routes.mass_bound (hs : Routes b A t)
    (hb : b ≤ 328536) (hn : 2^(b+141000) ≤ N) :
    6 * (N:ℚ) * mass A t ≤ 5 * 2^120 * (clockBand N).card := by
  classical
  have hd : Third.Within 20999 b 22 := by unfold Third.Within; omega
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
theorem Routes.of_mass (hs : Routes b A t) (hb : b ≤ 328536)
    (hp : 5 ≤ 6 * (2^65416 : ℚ) * mass A t) : AllCutoffs := by
  intro N
  apply merge (B:=469536) (by decide)
  intro hn
  have hm := hs.mass_bound hb ((Nat.pow_le_pow_right (by decide) (by omega : b+141000 ≤ 469536)).trans hn)
  exact Pool.bound (D:=0) (J:=120) (by simpa only [pow_zero,one_mul] using hm) hp (by decide)

theorem Routes.of_size (hs : Routes b A t) (hb : b ≤ 328536)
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
  apply hs.of_mass hb
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^k)
  have h₁ : (2:ℚ)^k ≤ 2^b * mass A t :=
    (show (2:ℚ)^k ≤ A.card by exact_mod_cast hk).trans hn
  calc
    _ ≤ 2^k * (6:ℚ) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ ≤ 2^b * mass A t * 6 := mul_le_mul_of_nonneg_right h₁ (by norm_num)
    _ ≤ 2^(65416+k) * mass A t * 6 := by gcongr; norm_num
    _ = _ := by rw [pow_add]; ring

#print axioms Apart.routes
#print axioms Routes.mass_bound
#print axioms Routes.of_mass
#print axioms Routes.of_size
end CollatzLocal.Narrow.Renew
end
