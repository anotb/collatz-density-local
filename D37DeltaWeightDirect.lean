module
public import D37DeltaPathUnit
import all Level.Five.GateNarrowThirdMany

/-! The visitor payment uses disjoint sets, so its overlap exponent is zero. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute

open Finset Five Fourth CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {M N b D E J R K P T F H Z d a t x y i j : ℕ} {S : Finset ℕ}
variable {W : ℕ → Finset BWord} {q : ℕ → BWord → BWord} {c : ℕ}

theorem direct_count (o : Offers S W q T R F H K a b c)
    (height : 10 ≤ a) (cut : b + 2 ≤ Z)
    (hclock : 100000000 * E + 41503751 * (R+K) ≤ 100000000*a + 50000000)
    (hp : J + 0 + (D+F+H) ≤ P)
    (hsrc : 5 ≤ 6 * (2:ℚ)^D * mass S) (free : CodedAt S W)
    (hs : LastHigh S T) (hn : 2^Z ≤ N)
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
  have hc := o.coded_count (N:=N) (U:=U) hs free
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

#print axioms direct_count
end CollatzLocal.Narrow.DensityRoute
end
