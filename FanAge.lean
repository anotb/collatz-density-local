module
public import D37DeltaWeightDirect
import all Level.Five.GateNarrowThirdMany

/-!
# Disjoint visitors from roots with a common first odd age

Before reaching one, different odd dates on the same trajectory have
different remaining odd ages. After reaching one, that trajectory cannot
contain another odd source above one. Thus the common age selects a unique
source date and the prefix code selects a unique ticket.
-/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute

open Finset Five Fourth CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {M N b D E J R K P T F H Z d a t x y i j : ℕ} {S : Finset ℕ}
variable {W : ℕ → Finset BWord} {q : ℕ → BWord → BWord} {c : ℕ}

def SameAge (S : Finset ℕ) : Prop :=
  ∃ i : ℕ, ∀ x ∈ S, (collatzAccel^[i] x = 1) ∧ (∀ j < i, collatzAccel^[j] x ≠ 1)

theorem SameAge.no_later (hs : SameAge S) (hx : x ∈ S) (hy : y ∈ S)
    (h1 : 1 < y) (hj : 0 < j) (he : collatzAccel^[j] x = y) : False := by
  obtain ⟨r,hr⟩ := hs
  have hit := (hr x hx).1
  rcases le_or_gt r j with h|h
  · rw [← Nat.sub_add_cancel h,Function.iterate_add_apply,hit,
      Function.iterate_fixed (show collatzAccel 1 = 1 by decide +kernel)] at he
    exact h1.ne he
  · apply (hr y hy).2 (r-j) (by omega)
    rw [← he, ← Function.iterate_add_apply,Nat.sub_add_cancel h.le,hit]

theorem SameAge.no_return (hs : SameAge S) (hx : x ∈ S) (hy : y ∈ S)
    (ho : Odd x) (hy' : Odd y) (h1 : 1 < y) (hi : 0 < i) (h : tmap^[i] x = y) : False := by
  obtain ⟨j,hj⟩ := shortcut_iter (tmap x) (i-1)
  rw [show tmap^[i-1] (tmap x) = y by
    rw [← Function.iterate_succ_apply, show (i-1).succ = i by omega, h], oddPart_of_odd hy'] at hj
  have he : 2 * tmap x = 3*x + 1 := by
    have hx' := Nat.odd_iff.mp ho
    rw [tmap, ite_eq_right (by omega)]
    omega
  have hu : oddPart (tmap x) = collatzAccel x := by
    rw [collatzAccel_eq_oddPart, ← he, oddPart_two_mul (by omega)]
  rw [hu, ← Function.iterate_succ_apply] at hj
  exact hs.no_later hx hy h1 (Nat.succ_pos j) hj.symm

theorem SameAge.single_source_date {n : ℕ} (hs : SameAge S) (hs₁ : 1 ≤ T)
    (hx : x ∈ S) (hy : y ∈ S) (ox : Odd x) (oy : Odd y)
    (lx : 2^T ≤ x) (ly : 2^T ≤ y) (h : tmap^[i] n = x) (h' : tmap^[j] n = y) : i = j := by
  have ht : 1 < 2^T := lt_of_lt_of_le (by decide : 1 < 2^1)
    (Nat.pow_le_pow_right (by decide) hs₁)
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (hs.no_return (i:=j-i) hx hy ox oy (ht.trans_le ly) (by omega) (by
      rw [← h, ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, h'])).elim
  · exact hij
  · exact (hs.no_return (i:=i-j) hy hx oy ox (ht.trans_le lx) (by omega) (by
      rw [← h', ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, h])).elim

variable (o : Offers S W q T R F H K a b c)
include o in
theorem Offers.same_inj {n : ℕ} {u v : Ticket} (hs : SameAge S) (hs₁ : 1 ≤ T)
    (hc : CodedAt S W) (hu : u ∈ S.sigma W) (hv : v ∈ S.sigma W)
    (h : tmap^[i] n = recv q u) (h' : tmap^[j] n = recv q v) : u = v := by
  obtain ⟨x,w⟩ := u
  obtain ⟨y,w'⟩ := v
  have hx : x ∈ S := (mem_sigma.mp hu).1
  have hy : y ∈ S := (mem_sigma.mp hv).1
  obtain ⟨lx,_,ox,_⟩ := o.source _ hx
  obtain ⟨ly,_,oy,_⟩ := o.source _ hy
  have ex : tmap^[(word q ⟨x,w⟩).length + i] n = x := by
    rw [Function.iterate_add_apply,h,tmap_iterate_of_bsrc ox.pos (o.spec hu)]
  have ey : tmap^[(word q ⟨y,w'⟩).length + j] n = y := by
    rw [Function.iterate_add_apply,h',tmap_iterate_of_bsrc oy.pos (o.spec hv)]
  have ht := hs.single_source_date hs₁ hx hy ox oy lx ly ex ey
  have hxy : x = y := ex.symm.trans ((congrArg (fun k => tmap^[k] n) ht).trans ey)
  subst y
  obtain ⟨r,hr,er⟩ := back_word n i
  obtain ⟨s,hs',es⟩ := back_word n j
  rw [h] at er
  rw [h'] at es
  have hw : bsrc (word q ⟨x,w⟩ ++ r) x = n := by
    rw [bsrc_append, o.spec hu,er]
  have hw' : bsrc (word q ⟨x,w'⟩ ++ s) x = n := by
    rw [bsrc_append,o.spec hv,es]
  have eq := eq_of_bsrc_eq ox.pos (by rw [List.length_append,List.length_append,hr,hs',ht]) hw hw'
  have h₁ : w <+: word q ⟨x,w⟩ ++ r := ⟨q x w ++ r, (List.append_assoc ..).symm⟩
  have h₂ : w' <+: word q ⟨x,w⟩ ++ r := by
    rw [eq]
    exact ⟨q x w' ++ s, (List.append_assoc ..).symm⟩
  have ew : w=w' := by
    rcases List.prefix_or_prefix_of_prefix h₁ h₂ with e|e
    · exact hc x hx w (mem_sigma.mp hu).2 w' (mem_sigma.mp hv).2 e
    · exact (hc x hx w' (mem_sigma.mp hv).2 w (mem_sigma.mp hu).2 e).symm
  rw [ew]

include o in
theorem Offers.same_count {U : Ticket → Finset ℕ} (hs : SameAge S) (hs₁ : 1 ≤ T)
    (hc : CodedAt S W)
    (hU : ∀ p ∈ S.sigma W, U p ⊆ clockBand N ∧ ∀ n ∈ U p, ∃ i, tmap^[i] n = recv q p) :
    ∑ p ∈ S.sigma W, (U p).card ≤ (clockBand N).card := by
  have hd : Set.PairwiseDisjoint (↑(S.sigma W) : Set Ticket) U := by
    intro x hx y hy ne
    refine disjoint_left.mpr ?_
    intro n hn hn'
    obtain ⟨i,hi⟩ := (hU x hx).2 n hn
    obtain ⟨j,hj⟩ := (hU y hy).2 n hn'
    exact ne (o.same_inj hs hs₁ hc hx hy hi hj)
  rw [←card_biUnion hd]
  refine card_le_card ?_
  intro n hn
  obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hn
  exact (hU u hu).1 hv

theorem same_count (o : Offers S W q T R F H K a b c)
    (height : 10 ≤ a) (cut : b + 2 ≤ Z)
    (hclock : 100000000 * E + 41503751 * (R+K) ≤ 100000000*a + 50000000)
    (hp : J + 0 + (D+F+H) ≤ P)
    (hsrc : 5 ≤ 6 * (2:ℚ)^D * mass S) (free : CodedAt S W)
    (hs : SameAge S) (hs₁ : 1 ≤ T) (hn : 2^Z ≤ N)
    (visits : ∀ u ∈ S.sigma W, Fourth.Visit E J N (recv q u)) :
    N ≤ 2^P * (clockBand N).card := by
  classical
  let I := S.sigma W
  have hN : 3 * 2^b ≤ N := by
    refine (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans ?_
    rw [← pow_add, Nat.add_comm]
    exact (Nat.pow_le_pow_right (by decide) cut).trans hn
  have ht (u : Ticket) (hu : u ∈ I) : 1024 ≤ recv q u :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) height).trans (o.height _ hu).1
  have hf (u : Ticket) (hu : u ∈ I) :
      ∃ U : Finset ℕ, 6*N ≤ 5*(2^J * recv q u)*U.card ∧ U ⊆ clockBand N ∧
        ∀ n ∈ U, ∃ i, tmap^[i] n = recv q u := by
    obtain ⟨i,hi,he⟩ := o.age hu
    have h3 := (Nat.mul_le_mul_left 3 (o.height u hu).2.le).trans hN
    exact (visits u hu).count (ht _ hu) h3 he
      (Third.from_budget height (o.height u hu).1 (by omega))
  choose! U hU using hf
  have hc := o.same_count (N:=N) (U:=U) hs hs₁ free
    (fun t ht => (hU t ht).2)
  have hu : (↑(∑ u ∈ I, (U u).card) : ℚ) ≤ 2^0 * (clockBand N).card := by
    rw [pow_zero,one_mul]
    exact_mod_cast hc
  have he := (joint_price (I:=I) (q:=q) (U:=U) (J:=J)
    (fun u hu => lt_of_lt_of_le (by decide : 0 < 1024) (ht u hu))
    (fun u hu => (hU u hu).1)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  apply bound he _ hp
  refine hsrc.trans ((mul_le_mul_of_nonneg_left o.priced (by positivity)).trans_eq ?_)
  rw [pow_add, pow_add]
  ring

#print axioms SameAge.single_source_date
#print axioms Offers.same_inj
#print axioms Offers.same_count
#print axioms same_count
end CollatzLocal.Narrow.DensityRoute
end
