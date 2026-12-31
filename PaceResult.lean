module

public import PaceTier
import all RiseFamily

/-!
# Score tests with no mandatory doublings

An odd member of the fast antichain already pays for the visit clock.
Extra powers of two and later siblings are optional. A successful stem
is counted once, using any one score witness. No independence assumption
is made about the arithmetic scores of these particular receivers.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew.Fast

open Finset Rise Fourth.Joint CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 66000

variable {A : Finset ℕ} {h y i j I c k root : ℕ}

private theorem strip (hy : Odd y) (i : ℕ) : oddPart (2^i*y) = y := by
  induction i with
  | zero => rw [pow_zero,one_mul,oddPart_of_odd hy]
  | succ i ih =>
    have := hy.pos
    rw [pow_succ',mul_assoc,oddPart_two_mul (by positivity),ih]

private theorem sibling_odd (hy : Odd y) (j : ℕ) : Odd (up^[j] y) := by
  cases j with
  | zero => exact hy
  | succ j => rw [Function.iterate_succ_apply',up]; exact Nat.odd_iff.mpr (by omega)

private theorem sibling_lt (hy : y < 2^h) (j : ℕ) : up^[j] y < 2^(h+2*j) := by
  induction j with
  | zero => exact hy
  | succ j ih =>
    rw [Function.iterate_succ_apply',up,show h+2*(j+1) = h+2*j+2 by omega,
      pow_add _ (h+2*j)]
    omega

theorem Receiver.sibling (hy : Receiver h y) (hc : 2*j+i ≤ I)
    (hs : Full (2^i*up^[j] y)) : Entry h I 0 (2^i*up^[j] y) y := by
  refine ⟨hy.2.1.trans ((Rise.up_le j y).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))),
    ?_,hs,j,?_⟩
  · calc
      _ < 2^i * 2^(h+2+2*j) := Nat.mul_lt_mul_of_pos_left (sibling_lt hy.2.2.1 j) (Nat.two_pow_pos _)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Function.iterate_zero_apply,strip (sibling_odd hy.1 j)]

/-- A member is already timely at rotation zero. -/
theorem Receiver.timely (hy : Receiver h y) (hl : 40000 ≤ h) (hi : i ≤ I) :
    Third.Timely 20999 (h+2+I) (2^i*y) := by
  obtain ⟨ho,hlo,hup,r,hr,hk⟩ := hy
  refine ⟨?_,h,r,by omega,hlo.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)),?_,?_⟩
  · rw [Nat.add_comm (h+2) I,pow_add]
    exact (Nat.mul_lt_mul_of_pos_left hup (Nat.two_pow_pos i)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
  · rwa [strip ho]
  omega

open Classical in
noncomputable def hits (A : Finset ℕ) (I : ℕ) : Finset ℕ :=
  A.filter fun y => ∃ i ≤ I, Full (2^i*y)

open Classical in
noncomputable def siblings (A : Finset ℕ) (I : ℕ) : Finset ℕ :=
  A.filter fun y => ∃ j i, 2*j+i ≤ I ∧ Full (2^i*up^[j] y)

theorem hits_subset (A : Finset ℕ) (I : ℕ) : hits A I ⊆ siblings A I := by
  classical
  intro y hy
  obtain ⟨ha,i,hi,hs⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨ha,0,i,by omega,hs⟩

theorem siblings_subset (ha : Cut (Receiver h) root A) (I : ℕ) :
    siblings A I ⊆ reached A h I 0 := by
  classical
  intro y hy
  obtain ⟨hy,j,i,hi,hs⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,0,le_rfl,_,(ha.good hy).sibling hi hs⟩

theorem of_siblings (ha : Cut (Receiver h) root A) (hl : 40000 ≤ h) (hu : h+2+I ≤ 328536)
    (hk : 2^k ≤ (siblings A I).card) (hp : h+2+I ≤ 65416+k) : AllCutoffs :=
  of_reached ha (by omega) (D:=0) (by unfold Fits; omega) hu
    (hk.trans (card_le_card (siblings_subset ha I))) hp

theorem of_hits (ha : Cut (Receiver h) root A) (hl : 40000 ≤ h) (hu : h+2+I ≤ 328536)
    (hk : 2^k ≤ (hits A I).card) (hp : h+2+I ≤ 65416+k) : AllCutoffs :=
  of_siblings ha hl hu (hk.trans (card_le_card (hits_subset A I))) hp

theorem of_fraction (ha : Cut (Receiver h) root A) (hl : 40000 ≤ h) (hu : h+2+I ≤ 328536)
    (hk : 2^(c+k) ≤ A.card) (hp : h+2+I ≤ 65416+k)
    (hs : A.card ≤ 2^c*(siblings A I).card) : AllCutoffs := by
  rw [pow_add] at hk
  exact of_siblings ha hl hu (Nat.le_of_mul_le_mul_left (hk.trans hs) (Nat.two_pow_pos _)) hp

/-- A single timely hit below the price threshold suffices. -/
theorem one_hit (hy : Receiver h y) (hl : 40000 ≤ h) (hu : h+2+2*j+i ≤ 65416)
    (hs : Full (2^i*up^[j] y)) : AllCutoffs := by
  classical
  have hy' : Reaches y := by
    obtain ⟨_,_,_,r,hr,_⟩ := hy
    exact ⟨r,hr⟩
  refine of_siblings (I:=2*j+i) (k:=0) (Cut.singleton hy' hy) hl (by omega) ?_ (by omega)
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_singleton_self _,j,i,le_rfl,hs⟩⟩

/-- The direct and rotated tests refer to the same antichain. A sibling
costs two bits. At budget 4,999 there are 6,252,500 pairs of indices. -/
theorem tests65536 :
    ∃ A : Finset ℕ, Cut (Receiver 65534) 5 A ∧ 2^52419 ≤ A.card ∧
      (A.card ≤ 2^52299*(hits A 0).card → AllCutoffs) ∧
      (A.card ≤ 2^47300*(hits A 4999).card → AllCutoffs) ∧
      (A.card ≤ 2^47300*(siblings A 4999).card → AllCutoffs) := by
  obtain ⟨S,hs,hk⟩ := receivers65536
  have direct := of_fraction (I:=0) (k:=120) (c:=52299) hs (by decide) (by decide) hk (by decide)
  have many := of_fraction (I:=4999) (k:=5119) (c:=47300) hs (by decide) (by decide) hk (by decide)
  exact ⟨S,hs,hk,fun h => direct (h.trans (Nat.mul_le_mul_left _ (card_le_card (hits_subset ..)))),
    fun h => many (h.trans (Nat.mul_le_mul_left _ (card_le_card (hits_subset ..)))),many⟩

/-- Any common forward odd count up to 34,487 allows all different
successful odd parts. With varying lengths count one per reached stem. -/
theorem deeper65536 (ha : Cut (Receiver 65534) 5 A) :
    (∀ d ≤ 34487, 2^5119 ≤ (atDepth A 65534 4999 d).card → AllCutoffs) ∧
    (2^5119 ≤ (reached A 65534 4999 34487).card → AllCutoffs) := by
  constructor
  · intro d hd hk
    exact of_depth ha (by decide) (by unfold Fits; omega) (by decide) hk (by decide)
  intro hk
  exact of_reached ha (by decide) (by unfold Fits; decide) (by decide) hk (by decide)

/-- Lowering the ceiling allows a single hit, including an earlier visit. -/
theorem tests60417 :
    ∃ A : Finset ℕ, Cut (Receiver 60415) 5 A ∧ 2^48324 ≤ A.card ∧
      ((siblings A 4999).Nonempty → AllCutoffs) ∧
      ((reached A 60415 4999 27840).Nonempty → AllCutoffs) := by
  obtain ⟨S,hs,hk⟩ := population (h:=60415) (k:=48324) (by decide) (by decide)
  refine ⟨S,hs,hk,?_,?_⟩
  · exact fun hp => of_siblings (k:=0) hs (by decide) (I:=4999) (by decide)
      (card_pos.mpr hp) (by decide)
  exact fun hp => of_reached (k:=0) (D:=27840) (I:=4999) hs (by decide)
    (by unfold Fits; decide) (by decide) (card_pos.mpr hp) (by decide)

#print axioms Receiver.sibling
#print axioms Receiver.timely
#print axioms of_hits
#print axioms of_siblings
#print axioms of_fraction
#print axioms one_hit
#print axioms tests65536
#print axioms deeper65536
#print axioms tests60417
end CollatzLocal.Narrow.Renew.Fast
end
