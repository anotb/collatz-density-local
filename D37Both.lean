module
public import CollatzPosDens.Maps.Collatz
public import CollatzPosDens.Maps.Syracuse
public import Level.Five.ClockCount
import Mathlib.Algebra.Order.Floor.Semifield

/-! For an odd start, the two reachability conditions are equivalent to
one ordinary trajectory stopped on its first visit to one. Its odd
departures count the odd entries before that visit, excluding the endpoint. -/
@[expose] public section
namespace CollatzLocal.FirstVisit
open Finset CollatzPosDens
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

variable {x y s t a b : ℕ}

def departures (x t : ℕ) := #{i ∈ range t | Odd (collatz^[i] x)}

theorem monotone (x : ℕ) (h : s ≤ t) : departures x s ≤ departures x t :=
  card_le_card (filter_subset_filter _ (range_mono h))

theorem step (x t : ℕ) :
    departures x (t+1) = departures (collatz x) t + if Odd x then 1 else 0 := by
  unfold departures
  simp only [card_filter,sum_range_succ',Function.iterate_succ_apply,Function.iterate_zero_apply]
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro i _
    split_ifs with h
    · exact ite_eq_left h
    exact ite_eq_right h
  split_ifs with h
  · exact ite_eq_left h
  exact ite_eq_right h

theorem half_step (x t : ℕ) : departures (2*x) (t+1) = departures x t := by
  rw [step,collatz_two_mul,ite_eq_right (show ¬ Odd (2*x) by simp [Nat.odd_iff]),add_zero]

theorem halve (k y t : ℕ) :
    collatz^[k+t] (2^k*y)=collatz^[t] y ∧
    departures (2^k*y) (k+t)=departures y t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,pow_succ',mul_assoc,Function.iterate_succ_apply,collatz_two_mul,half_step]
    exact ih

theorem expansion (hx : Odd x) (s : ℕ) :
    ∃ u, collatz^[u] x = collatzAccel^[s] x ∧ departures x u = s := by
  induction s generalizing x with
  | zero => exact ⟨0,rfl,by simp [departures]⟩
  | succ s ih =>
    obtain ⟨t,he,hd⟩ := ih (odd_collatzAccel x)
    let k := padicValNat 2 (3*x+1)
    have hf : collatz x=2^k*collatzAccel x :=
      (collatz_of_odd hx).trans (two_pow_mul_collatzAccel x).symm
    obtain ⟨hh,hv⟩ := halve k (collatzAccel x) t
    refine ⟨k+t+1,?_,?_⟩
    · rw [Function.iterate_succ_apply,Function.iterate_succ_apply,hf,hh,he]
    rw [step,hf,hv,hd,ite_eq_left hx]

theorem strip {k : ℕ} (h : collatz^[t] (2^k*y) = 1) :
    ∃ u, t=k+u ∧ collatz^[u] y = 1 ∧ departures y u = departures (2^k*y) t := by
  induction k generalizing t with
  | zero =>
    simp only [pow_zero,one_mul] at *
    exact ⟨t,(Nat.zero_add t).symm,h,rfl⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h ⊢
    cases t with
    | zero =>
      rw [Function.iterate_zero_apply] at h
      omega
    | succ t =>
      rw [Function.iterate_succ_apply,collatz_two_mul] at h
      obtain ⟨u,ht,he,hd⟩ := ih h
      exact ⟨u,by omega,he,hd.trans (half_step _ _).symm⟩

theorem compression (hx : Odd x) (h : collatz^[t] x = 1) :
    collatzAccel^[departures x t] x = 1 := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    cases t with
    | zero => simpa [departures] using h
    | succ t =>
      have hf : collatz x=2^padicValNat 2 (3*x+1)*collatzAccel x :=
        (collatz_of_odd hx).trans (two_pow_mul_collatzAccel x).symm
      rw [Function.iterate_succ_apply,hf] at h
      obtain ⟨u,ht,he,hd⟩ := strip h
      rw [step,ite_eq_left hx,Function.iterate_succ_apply,hf,← hd]
      exact ih u (by omega) (odd_collatzAccel x) he

def Once (x a b : ℕ) : Prop :=
  ∃ t ≤ a, collatz^[t] x = 1 ∧ (∀ i < t, collatz^[i] x ≠ 1) ∧ departures x t ≤ b

theorem both (hx : Odd x) :
    (ReachWithin collatz 1 x a ∧ ReachWithin collatzAccel 1 x b) ↔ Once x a b := by
  classical
  constructor
  · rintro ⟨⟨t,ht,he⟩, ⟨s,hs,hf⟩⟩
    obtain ⟨u,hu,hd⟩ := expansion hx s
    have hp : ∃ k, collatz^[k] x = 1 := ⟨t,he⟩
    refine ⟨Nat.find hp,(Nat.find_min' hp he).trans ht,Nat.find_spec hp,?_,?_⟩
    · exact fun i hi => Nat.find_min hp hi
    exact (monotone x (Nat.find_min' hp (hu.trans hf))).trans (hd.le.trans hs)
  · rintro ⟨t,ht,he,_,hb⟩
    exact ⟨⟨t,ht,he⟩,⟨departures x t,hb,compression hx he⟩⟩

open scoped Classical in
noncomputable def band (N : ℕ) :=
  {x ∈ range N | N < 3*x ∧ Odd x ∧
    Once x ⌊(10.42818:ℝ)*Real.log x⌋₊ ⌊(3.47606:ℝ)*Real.log x⌋₊}

theorem band_eq (N : ℕ) : Five.clockBand N = band N := by
  ext x
  simp only [Five.clockBand,band,mem_filter]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hx => both hx

theorem count {P N : ℕ}
    (h : ⌊(1 / 2 ^ P : ℚ) * N⌋₊ ≤ (Five.clockBand N).card) :
    N / 2^P ≤ (band N).card := by
  rw [Five.clock_floor_cast,band_eq] at h
  rw [← Nat.floor_div_eq_div (K:=ℝ) N (2^P)]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

#print axioms expansion
#print axioms compression
#print axioms both
#print axioms band_eq
#print axioms count
end CollatzLocal.FirstVisit
end
