module
public import PlusStages
public import PlusPool
public import PaceResult
import all PaceResult
import all RiseFamily

/-!
# Score arguments for the mixed tree

The scoring predicate and the three finite sets are shared with the
earlier fast receiver theorem. At depth d, increasing the lower height
by a bits pays for the additional odd steps when 41503751d ≤ 10^8 a.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Finset Rise Fourth.Joint CollatzPosDens.Level.FixedTime
open Renew (AllCutoffs Routes Apart Stem Enters)
open Renew.Fast (atDepth reached siblings hits Entry hits_subset)

set_option maxHeartbeats 900000

variable {A : Finset ℕ} {y z h i j a b c d k root I D : ℕ}

theorem Receiver.large (hy : Receiver h y) (hh : 10 ≤ h) : 1 < y :=
  (by decide : 1 < 2^10).trans_le ((Nat.pow_le_pow_right (by decide) hh).trans hy.2.1)

theorem Receiver.entry (hy : Receiver h y) (hh : 10 ≤ h) (hf : 41503751*D ≤ 100000000*a)
    (hd : d ≤ D) (ht : 2^(h+a) ≤ z) (hu : z < 2^b) (he : Enters d (oddPart z) y) :
    Third.Timely 20999 b z := by
  have large := hy.large hh
  obtain ⟨_,_,_,r,hr,hr'⟩ := hy
  obtain ⟨j,hj⟩ := he
  refine ⟨hu,h+a,r+d,by omega,ht,?_,by omega⟩
  rw [Function.iterate_add_apply,hj]
  cases r with
  | zero => simp only [Function.iterate_zero_apply] at hr; omega
  | succ r =>
    rw [Function.iterate_succ_apply, Rise.sibling_next]
    exact hr

theorem Receiver.sibling (hy : Receiver h y) (hc : 2*j+i ≤ I)
    (hs : Full (2^i*up^[j] y)) : Entry h I 0 (2^i*up^[j] y) y := by
  refine ⟨hy.2.1.trans ((Rise.up_le j y).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))),
    ?_,hs,j,?_⟩
  · calc
      _ < 2^i * 2^(h+2+2*j) := Nat.mul_lt_mul_of_pos_left (Renew.Fast.sibling_lt hy.2.2.1 j)
          (Nat.two_pow_pos _)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Function.iterate_zero_apply,Renew.Fast.strip (Renew.Fast.sibling_odd hy.1 j)]

theorem siblings_subset (ha : Renew.Cut (Receiver h) root A) (I : ℕ) :
    siblings A I ⊆ reached A h I 0 := by
  classical
  intro y hy
  obtain ⟨hy,j,i,hi,hs⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,0,le_rfl,_,(ha.good hy).sibling hi hs⟩

theorem depth_routes (ha : Renew.Cut (Receiver h) root A) (hh : 10 ≤ h)
    (hf : 41503751*d ≤ 100000000*a) (I : ℕ) :
    ∃ t, Routes (h+a+2+I) (atDepth A (h+a) I d) t := by
  classical
  have witness (u : ℕ) (hu : u ∈ atDepth A (h+a) I d) :
      ∃ z, oddPart z = u ∧ ∃ y ∈ A, Entry (h+a) I d z y := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact ⟨z,rfl,(mem_filter.mp hz).2⟩
  choose! t ht using witness
  refine ⟨t,ha.apart.at_depth (d:=d) (fun _ hy => (ha.good hy).large hh) ?_⟩
  intro u hu
  obtain ⟨he,y,hy,ht',hu',hs,hd⟩ := ht u hu
  exact ⟨he,⟨(ha.good hy).entry hh hf le_rfl ht' hu' hd,hs⟩,y,hy,he ▸ hd⟩

theorem reached_routes (ha : Renew.Cut (Receiver h) root A) (hh : 10 ≤ h)
    (hf : 41503751*D ≤ 100000000*a) (I : ℕ) :
    ∃ t, Routes (h+a+2+I) (reached A (h+a) I D) t := by
  classical
  have sub {u : ℕ} (hu : u ∈ reached A (h+a) I D) : u ∈ A := (mem_filter.mp hu).1
  have ha' : Apart (reached A (h+a) I D) :=
    fun _ hu _ hv _ hx h₁ h₂ => ha.apart (sub hu) (sub hv) hx h₁ h₂
  have witness (u : ℕ) (hu : u ∈ reached A (h+a) I D) :
      ∃ z, Stem (oddPart z) u ∧ Pool.Qualifies (h+a+2+I) z := by
    obtain ⟨_,d,hd,z,ht,hz,hs,he⟩ := mem_filter.mp hu
    exact ⟨z,he.stem,(ha.good (sub hu)).entry hh hf hd ht hz he,hs⟩
  choose! t ht using witness
  exact ⟨t,ha'.routes ht⟩

theorem Certificate.of_depth (t : Certificate nine 206)
    (ha : Renew.Cut (Receiver h) root A) (hh : 10 ≤ h)
    (hf : 41503751*d ≤ 100000000*a) (hu : h+a+2+I ≤ 514144)
    (hk : 2^k ≤ (atDepth A (h+a) I d).card) (hp : h+a+2+I ≤ 65416+k) : AllCutoffs := by
  obtain ⟨_,ht⟩ := depth_routes ha hh hf I
  exact t.of_size ht hu hk hp

theorem Certificate.of_reached (t : Certificate nine 206)
    (ha : Renew.Cut (Receiver h) root A) (hh : 10 ≤ h)
    (hf : 41503751*D ≤ 100000000*a) (hu : h+a+2+I ≤ 514144)
    (hk : 2^k ≤ (reached A (h+a) I D).card) (hp : h+a+2+I ≤ 65416+k) : AllCutoffs := by
  obtain ⟨_,ht⟩ := reached_routes ha hh hf I
  exact t.of_size ht hu hk hp

theorem Certificate.of_siblings (t : Certificate nine 206)
    (ha : Renew.Cut (Receiver h) root A) (hl : 10 ≤ h) (hu : h+2+I ≤ 514144)
    (hk : 2^k ≤ (siblings A I).card) (hp : h+2+I ≤ 65416+k) : AllCutoffs :=
  t.of_reached (a:=0) (D:=0) ha hl (by decide) hu
    (hk.trans (card_le_card (siblings_subset ha I))) hp

theorem Certificate.of_fraction (t : Certificate nine 206)
    (ha : Renew.Cut (Receiver h) root A) (hl : 10 ≤ h) (hu : h+2+I ≤ 514144)
    (hk : 2^(c+k) ≤ A.card) (hp : h+2+I ≤ 65416+k)
    (hs : A.card ≤ 2^c*(siblings A I).card) : AllCutoffs := by
  rw [pow_add] at hk
  exact t.of_siblings ha hl hu (Nat.le_of_mul_le_mul_left (hk.trans hs) (Nat.two_pow_pos _)) hp

/-- Population and an explicit sufficient score fraction at any covered scale. -/
theorem Support.test (t : Support nine 206 45774 134217727)
    (hl : 38435 ≤ h) (hu : h+2+I ≤ 514144)
    (hk : 38651 + 10*(c+k) ≤ 9*h) (hp : h+2+I ≤ 65416+k) :
    ∃ A, Renew.Cut (Receiver h) 5 A ∧ 2^(c+k) ≤ A.card ∧
      (A.card ≤ 2^c*(hits A I).card → AllCutoffs) ∧
      (A.card ≤ 2^c*(siblings A I).card → AllCutoffs) := by
  obtain ⟨A,ha,hg⟩ := t.population hl (by omega) hk
  have v := t.cert.of_fraction ha (by omega) hu hg hp
  exact ⟨A,ha,hg,fun h => v (h.trans (Nat.mul_le_mul_left _ (card_le_card (hits_subset A I)))),v⟩

#print axioms Receiver.entry
#print axioms Receiver.sibling
#print axioms depth_routes
#print axioms reached_routes
#print axioms Certificate.of_depth
#print axioms Certificate.of_reached
#print axioms Certificate.of_siblings
#print axioms Certificate.of_fraction
#print axioms Support.test
end CollatzLocal.Narrow.RangePlus
end
