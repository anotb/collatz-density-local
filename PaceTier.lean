module

public import PaceGrowth
public import RenewPool
import all RenewAntichain
import all RiseFamily

/-!
# Counting several successful receivers per stem

At a common forward odd count, different successful odd parts are
incomparable. A second visit on the same path would lead to a second
visit to a sibling, and hence a repeated successor before reaching one.
Thus every such odd part contributes its full price, even above the
same original cut vertex.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Finset Rise Fourth.Joint CollatzPosDens.Level.FixedTime

/-- At precisely d odd departures, arrive at y or one of its later siblings. -/
def Enters (d z y : ℕ) : Prop := ∃ k, collatzAccel^[d] z = up^[k] y

variable {A B : Finset ℕ} {b d z y : ℕ} {t : ℕ → ℕ}

theorem Enters.stem (h : Enters d z y) : Stem z y := ⟨d,h⟩

/-- A common odd count permits every different odd part, including
multiple representatives of the same stem. -/
theorem Apart.at_depth (ha : Apart A) (hl : ∀ y ∈ A, 1 < y)
    (hs : ∀ z ∈ B, oddPart (t z) = z ∧ Pool.Qualifies b (t z) ∧
      ∃ y ∈ A, Enters d z y) : Routes b B t := by
  refine ⟨fun z hz => (hs z hz).2.1,?_⟩
  intro u hu v hv x hx h₁ h₂
  obtain ⟨hu',_,a,ha',k,hk⟩ := hs u hu
  obtain ⟨hv',_,a',ha'',l,hl'⟩ := hs v hv
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  rw [hu'] at hi
  rw [hv'] at hj
  have hi' : collatzAccel^[d+i] x = up^[k] a := by rw [Function.iterate_add_apply,hi,hk]
  have hj' : collatzAccel^[d+j] x = up^[l] a' := by rw [Function.iterate_add_apply,hj,hl']
  have he := ha ha' ha'' hx ⟨d+i,k,hi'⟩ ⟨d+j,l,hj'⟩
  subst a'
  have same : collatzAccel (collatzAccel^[d+i] x) = collatzAccel (collatzAccel^[d+j] x) := by
    rw [hi',hj',Rise.sibling_next,Rise.sibling_next]
  have hlarge := hl a ha'
  rcases lt_trichotomy i j with h | h | h
  · have := later hx (Nat.add_lt_add_left h d) same
    have := Rise.up_le l a
    omega
  · subst j
    exact hi.symm.trans hj
  · have := later hx (Nat.add_lt_add_left h d) same.symm
    have := Rise.up_le k a
    omega

namespace Fast

variable {h I D k root : ℕ}

def Fits (h D : ℕ) : Prop :=
  100000000*20999 + 41503751*(10*(h+2)/9 + D) ≤ 100000000*h + 50000000

theorem Receiver.large (hy : Receiver h y) (hh : 10 ≤ h) : 1 < y :=
  (by decide : 1 < 2^10).trans_le ((Nat.pow_le_pow_right (by decide) hh).trans hy.2.1)

theorem Receiver.entry (hy : Receiver h y) (hh : 10 ≤ h) (hf : Fits h D)
    (hd : d ≤ D) (ht : 2^h ≤ z) (hu : z < 2^b) (he : Enters d (oddPart z) y) :
    Third.Timely 20999 b z := by
  have large := hy.large hh
  obtain ⟨_,_,_,r,hr,hr'⟩ := hy
  obtain ⟨j,hj⟩ := he
  refine ⟨hu,h,r+d,hh,ht,?_,?_⟩
  · rw [Function.iterate_add_apply,hj]
    cases r with
    | zero => simp only [Function.iterate_zero_apply] at hr; omega
    | succ r =>
      rw [Function.iterate_succ_apply, Rise.sibling_next]
      exact hr
  have hr₀ : r ≤ 10*(h+2)/9 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add hr₀ hd)) _).trans hf

/-- A score hit at a prescribed depth into y's stem. -/
def Entry (h I d z y : ℕ) : Prop :=
  2^h ≤ z ∧ z < 2^(h+2+I) ∧ Full z ∧ Enters d (oddPart z) y

open Classical in
noncomputable def atDepth (A : Finset ℕ) (h I d : ℕ) : Finset ℕ :=
  ((range (2^(h+2+I))).filter fun z => ∃ y ∈ A, Entry h I d z y).image oddPart

open Classical in
noncomputable def reached (A : Finset ℕ) (h I D : ℕ) : Finset ℕ :=
  A.filter fun y => ∃ d ≤ D, ∃ z, Entry h I d z y

/-- Fixed forward length, counting distinct successful odd parts. -/
theorem depth_routes (ha : Cut (Receiver h) root A) (hh : 10 ≤ h) (hf : Fits h d) (I : ℕ) :
    ∃ t, Routes (h+2+I) (atDepth A h I d) t := by
  classical
  have witness (u : ℕ) (hu : u ∈ atDepth A h I d) :
      ∃ z, oddPart z = u ∧ ∃ y ∈ A, Entry h I d z y := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact ⟨z,rfl,(mem_filter.mp hz).2⟩
  choose! t ht using witness
  refine ⟨t,ha.apart.at_depth (d:=d) (fun _ hy => (ha.good hy).large hh) ?_⟩
  intro u hu
  obtain ⟨he,y,hy,ht',hu',hs,hd⟩ := ht u hu
  exact ⟨he,⟨(ha.good hy).entry hh hf le_rfl ht' hu' hd,hs⟩,y,hy,he ▸ hd⟩

/-- Variable forward lengths, counting each reached stem once. -/
theorem reached_routes (ha : Cut (Receiver h) root A) (hh : 10 ≤ h) (hf : Fits h D) (I : ℕ) :
    ∃ t, Routes (h+2+I) (reached A h I D) t := by
  classical
  have sub {u : ℕ} (hu : u ∈ reached A h I D) : u ∈ A := (mem_filter.mp hu).1
  have ha' : Apart (reached A h I D) :=
    fun _ hu _ hv _ hx h₁ h₂ => ha.apart (sub hu) (sub hv) hx h₁ h₂
  have witness (u : ℕ) (hu : u ∈ reached A h I D) :
      ∃ z, Stem (oddPart z) u ∧ Pool.Qualifies (h+2+I) z := by
    obtain ⟨_,d,hd,z,ht,hz,hs,he⟩ := mem_filter.mp hu
    exact ⟨z,he.stem,(ha.good (sub hu)).entry hh hf hd ht hz he,hs⟩
  choose! t ht using witness
  exact ⟨t,ha'.routes ht⟩

theorem of_depth (ha : Cut (Receiver h) root A) (hh : 10 ≤ h) (hf : Fits h d)
    (hu : h+2+I ≤ 328536) (hk : 2^k ≤ (atDepth A h I d).card)
    (hp : h+2+I ≤ 65416+k) : AllCutoffs := by
  obtain ⟨_,ht⟩ := depth_routes ha hh hf I
  exact ht.of_size hu hk hp

theorem of_reached (ha : Cut (Receiver h) root A) (hh : 10 ≤ h) (hf : Fits h D)
    (hu : h+2+I ≤ 328536) (hk : 2^k ≤ (reached A h I D).card)
    (hp : h+2+I ≤ 65416+k) : AllCutoffs := by
  obtain ⟨_,ht⟩ := reached_routes ha hh hf I
  exact ht.of_size hu hk hp

#print axioms Apart.at_depth
#print axioms Receiver.entry
#print axioms depth_routes
#print axioms reached_routes
#print axioms of_depth
#print axioms of_reached
end Fast
end CollatzLocal.Narrow.Renew
end
