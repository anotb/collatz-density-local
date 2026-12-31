module
public import D37Stage
public import DensityCross27
import all Level.Five.GateNarrowThirdMany
import Mathlib.Tactic.Linarith

/-! If the choices at each last high site form a prefix code, any start
can visit at most one of the resulting receivers. There is no time factor. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute
open Finset Five Fourth CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {M N b D E J R K P T F H Z d a t x y i j : ℕ} {S : Finset ℕ}
variable {W : ℕ → Finset BWord} {q : ℕ → BWord → BWord} {c : ℕ}

def CodedAt (S : Finset ℕ) (W : ℕ → Finset BWord) := ∀ x ∈ S, Port.Stage.Free (W x)

private theorem bit (n : ℕ) : ∃ b : Bool, bstep b (tmap n) = n := by
  by_cases he : n%2 = 0
  · refine ⟨false,?_⟩
    have h : 2*tmap n = n := by rw [tmap,ite_eq_left he]; omega
    change 2*(tmap n:ℚ) = n
    exact_mod_cast h
  · refine ⟨true,?_⟩
    have h : 2*tmap n = 3*n+1 := by rw [tmap,ite_eq_right he]; omega
    have h' : 2*(tmap n:ℚ) = 3*n+1 := by exact_mod_cast h
    change (2*(tmap n:ℚ)-1)/3 = n
    linarith only [h']

theorem back_word (n i : ℕ) :
    ∃ w : BWord, w.length = i ∧ bsrc w (tmap^[i] n) = n := by
  induction i generalizing n with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ i ih =>
    obtain ⟨w,hl,he⟩ := ih (tmap n)
    obtain ⟨b,hb⟩ := bit n
    refine ⟨w ++ [b],by simp [hl],?_⟩
    rw [bsrc_append,Function.iterate_succ_apply,he]
    exact hb

variable (o : Offers S W q T R F H K a b c)
include o in
theorem Offers.coded_inj {n : ℕ} {u v : Ticket} (hs : LastHigh S T)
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
  have ht := single_source_date hs hx hy ox oy lx ly ex ey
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
theorem Offers.coded_count {U : Ticket → Finset ℕ} (hs : LastHigh S T)
    (hc : CodedAt S W)
    (hU : ∀ p ∈ S.sigma W, U p ⊆ clockBand N ∧ ∀ n ∈ U p, ∃ i, tmap^[i] n = recv q p) :
    ∑ p ∈ S.sigma W, (U p).card ≤ (clockBand N).card := by
  have hd : Set.PairwiseDisjoint (↑(S.sigma W) : Set Ticket) U := by
    intro x hx y hy ne
    refine disjoint_left.mpr ?_
    intro n hn hn'
    obtain ⟨i,hi⟩ := (hU x hx).2 n hn
    obtain ⟨j,hj⟩ := (hU y hy).2 n hn'
    exact ne (o.coded_inj hs hc hx hy hi hj)
  rw [←card_biUnion hd]
  refine card_le_card ?_
  intro n hn
  obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hn
  exact (hU u hu).1 hv

#print axioms back_word
#print axioms Offers.coded_inj
#print axioms Offers.coded_count
end CollatzLocal.Narrow.DensityRoute
end
