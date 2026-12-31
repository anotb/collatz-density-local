module
public import PlusSeed
public import PlusCount

/-!
# Two stages of mutually separated receivers

At the first threshold every surviving stem has saved 21001 halvings.
Each seed starts the faster-growing table with zero local credits. The
two estimates multiply because subtrees below different stems stay apart.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Finset
open CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 40000

variable {Q R : ℕ → Prop} {A : Finset ℕ} {y k j h : ℕ}

theorem extend (ha : Renew.Cut Q y A) (k : ℕ)
    (hs : ∀ z, Q z → ∃ B, Renew.Cut R z B ∧ k ≤ B.card) :
    ∃ B, Renew.Cut R y B ∧ A.card*k ≤ B.card := by
  classical
  choose! U hu using fun z hz => hs z (ha.good hz)
  have hd : Set.PairwiseDisjoint (A : Set ℕ) U := by
    intro u hu' v hv ne
    refine disjoint_left.mpr fun z hz hz' => ne ?_
    exact ha.apart hu' hv ((hu u hu').1.ends hz)
      ((hu u hu').1.below hz (.self z)) ((hu v hv).1.below hz' (.self z))
  refine ⟨A.biUnion U,⟨?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨u,h,h'⟩ := mem_biUnion.mp hz
    exact (hu u h).1.good h'
  · intro z hz
    obtain ⟨u,h,h'⟩ := mem_biUnion.mp hz
    exact (hu u h).1.ends h'
  · intro z hz x hx
    obtain ⟨u,h,h'⟩ := mem_biUnion.mp hz
    exact ha.below h ((hu u h).1.below h' hx)
  · intro z hz v hv x hx h₁ h₂
    obtain ⟨a,ha',hz'⟩ := mem_biUnion.mp hz
    obtain ⟨b,hb',hv'⟩ := mem_biUnion.mp hv
    have := ha.apart ha' hb' hx ((hu a ha').1.below hz' h₁) ((hu b hb').1.below hv' h₂)
    subst b
    exact (hu a ha').1.apart hz' hv' hx h₁ h₂
  rw [card_biUnion hd]
  calc
    _ = ∑ _ ∈ A, k := by simp
    _ ≤ _ := sum_le_sum fun z hz => (hu z hz).2

def Receiver (h y : ℕ) : Prop :=
  Odd y ∧ 2^h ≤ y ∧ y < 2^(h+2) ∧
    ∃ r, collatzAccel^[r] y = 1 ∧ 100000000*20999 + 41503751*r ≤ 100000000*h + 50000000

theorem saved_path (hh : h ≤ 514142) :
    Walk (3*2^h) 1 (fun c y => Saved c y ∧ y < 4*2^h) (Receiver h) := by
  refine ⟨fun _ _ s => s.1.active,?_,?_,?_,?_⟩
  · intro c y hs ht
    have hu : y < 2^(h+2) := by rw [pow_add,mul_comm]; exact hs.2
    exact ⟨hs.1.2.2.1,by omega,hu,hs.1.clock hu hh⟩
  · intro c y hs ht
    exact ⟨hs.1.rise,by omega⟩
  · intro c y hs ht hc hy
    have := Rise.relation_one hy
    exact ⟨hs.1.one hc hy,by omega⟩
  · intro c y hs ht hc hy
    have := Rise.relation_two hy
    exact ⟨hs.1.two hc hy,by omega⟩

private theorem price : (134217727:ℕ)^10 ≤ 2^116 * 45774^10 := by decide +kernel

private theorem growth {v d : ℕ} (hv : 45774 ≤ v) (hy : y < 2^j)
    (hg : (3*2^h)^9 * v^10 ≤ 1^9 * 134217727^10 * (3*y+1)^9 * d^10)
    (hk : 116 + 9*j + 10*k ≤ 9*h) : 2^k ≤ d := by
  have hs : (2^h)^9 ≤ 2^116 * (2^j)^9 * d^10 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^9 * 45774^10)
    calc
      _ = (3*2^h)^9 * 45774^10 := by rw [mul_pow]; ring
      _ ≤ (3*2^h)^9 * v^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
      _ ≤ 1^9 * 134217727^10 * (3*y+1)^9 * d^10 := hg
      _ ≤ 1^9 * (2^116 * 45774^10) * (3*2^j)^9 * d^10 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ price)
          (Nat.pow_le_pow_left (by omega : 3*y+1 ≤ 3*2^j) 9))
      _ = _ := by rw [mul_pow]; ring
  apply (Nat.pow_le_pow_iff_left (by decide : (10:ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^116 * (2^j)^9)
  refine le_trans ?_ hs
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Support.expand (t : Support nine 206 45774 134217727)
    (hl : 38435 ≤ h) (hh : h ≤ 514142) (hk : 346031 + 10*k ≤ 9*h)
    (z : ℕ) (hz : First.Seed 38433 z) :
    ∃ A, Renew.Cut (Receiver h) z A ∧ 2^k ≤ A.card := by
  obtain ⟨w,t',lo,hi⟩ := t
  obtain ⟨hy,hu,c,hc⟩ := hz
  have hu' : z < 4*2^h :=
    (hu.trans_le (Nat.pow_le_pow_right (by decide) hl)).trans_le
      (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨A,ha,hg⟩ := t'.grow (saved_path hh) (by decide) hi
    (c:=0) (y:=z) ⟨promote hc hy,hu'⟩
  exact ⟨A,ha,growth (lo z) hu hg hk⟩

theorem Support.population (t : Support nine 206 45774 134217727)
    (hl : 38435 ≤ h) (hh : h ≤ 514142) (hk : 38651 + 10*k ≤ 9*h) :
    ∃ A, Renew.Cut (Receiver h) 5 A ∧ 2^k ≤ A.card := by
  obtain ⟨A,ha,hk'⟩ := First.starters
  by_cases he : 346031 ≤ 9*h
  · obtain ⟨B,hb,hh'⟩ := extend ha (2^(k-30738)) (t.expand hl hh (by omega))
    refine ⟨B,hb,?_⟩
    calc
      _ ≤ 2^(30738+(k-30738)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2^30738*2^(k-30738) := by rw [pow_add]
      _ ≤ A.card*2^(k-30738) := Nat.mul_le_mul_right _ hk'
      _ ≤ _ := hh'
  have initial (z : ℕ) (hz : First.Seed 38433 z) :
      ∃ B, Renew.Cut (Receiver h) z B ∧ 1 ≤ B.card := by
    obtain ⟨hy,hu,c,hc⟩ := hz
    have hu' : z < 4*2^h :=
      (hu.trans_le (Nat.pow_le_pow_right (by decide) hl)).trans_le
        (Nat.le_mul_of_pos_left _ (by decide))
    obtain ⟨w,t',lo,hi⟩ := t
    obtain ⟨B,hb,hg⟩ := t'.grow (saved_path hh) (by decide) hi
      (c:=0) (y:=z) ⟨promote hc hy,hu'⟩
    refine ⟨B,hb,?_⟩
    have hv : 0 < w 0 z := (by decide : 0 < 45774).trans_le (lo z)
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hzero), zero_pow (by decide : (10:ℕ) ≠ 0),mul_zero] at hg
    exact (by positivity : 0 < (3*2^h)^9 * w 0 z^10).not_ge hg
  obtain ⟨B,hb,hb'⟩ := extend ha 1 initial
  rw [mul_one] at hb'
  exact ⟨B,hb, (Nat.pow_le_pow_right (by decide) (by omega : k ≤ 30738)).trans (hk'.trans hb')⟩

#print axioms extend
#print axioms saved_path
#print axioms Support.expand
#print axioms Support.population
end CollatzLocal.Narrow.RangePlus
end
