module

public import NearVisit
public import Level.Five.GateNarrowThirdMany
import all Level.Five.GateNarrowThirdMany
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A single price for receivers at different heights

Every counted start goes through a receiver and hits 1 on both
clocks. A start can pay at most once per receiver. We keep the
reciprocal of each receiver until after summing the incidences.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Rise.Pool

open Finset Five Fourth Fourth.Joint CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 500000
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {N t b D J E L P : ℕ} {A : Finset ℕ}

def Qualifies (b t : ℕ) : Prop :=
  Third.Timely 20999 b t ∧ Full t

def mass (A : Finset ℕ) : ℚ := ∑ t ∈ A, (1 : ℚ) / t

theorem fibres (h : Qualifies b t) (hd : Third.Within 20999 b D)
    (hn : 2^(b+141000) ≤ N) :
    ∃ U : Finset ℕ, 6*N ≤ 5*(2^120*t)*U.card ∧ 4 < t ∧ U ⊆ clockBand N ∧
      (∀ n ∈ U, ∃ i, collatz^[i] n = t) ∧ ∃ j ≤ 2^D, collatz^[j] t = 1 := by
  obtain ⟨⟨hu,a,r,ha,hl,hr,hp⟩,hf⟩ := h
  have ht : 1024 ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans hl
  have hm : 2^141000 * t ≤ N :=
    (scale_price hu.le (Nat.add_comm _ _)).trans hn
  have h3 := (Nat.mul_le_mul_right t (by decide : 3 ≤ 2^141000)).trans hm
  obtain ⟨U,hU,hs,hh⟩ := (hf.visit20999 (by omega) hm).count ht h3 hr
    (Third.from_budget ha hl hp)
  refine ⟨U,hU,by omega,hs,?_,Third.bounded_return ht hu hr hd hl hp⟩
  intro n hn
  obtain ⟨i,hi⟩ := hh n hn
  obtain ⟨k,hk⟩ := Third.ordinary_of_shortcut i n
  exact ⟨k,hk.trans hi⟩

theorem add_prices {U : ℕ → Finset ℕ}
    (ht : ∀ t ∈ A, 0 < t)
    (hc : ∀ t ∈ A, 6 * N ≤ 5 * (2^J*t) * (U t).card) :
    6 * (N:ℚ) * mass A ≤ 5 * 2^J * (∑ t ∈ A, (U t).card : ℕ) := by
  unfold mass
  rw [mul_sum, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun t h => ?_
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by exact_mod_cast ht t h : (0:ℚ) < t)]
  have ht' : 6 * (N:ℚ) ≤ 5 * (2^J*(t:ℚ)) * (U t).card := by exact_mod_cast hc t h
  exact ht'.trans_eq (by ring)

theorem estimate (h : ∀ t ∈ A, Qualifies b t)
    (hd : Third.Within 20999 b D) (hn : 2^(b+141000) ≤ N) :
    6 * (N:ℚ) * mass A ≤ 5 * 2^120 * (2^D * (clockBand N).card : ℚ) := by
  classical
  choose! U hU using fun t ht => fibres (h t ht) hd hn
  have he : ∑ t ∈ A, (U t).card ≤ 2^D * (clockBand N).card :=
    Third.sum_through fun t ht => (hU t ht).2
  have hu : (↑(∑ t ∈ A, (U t).card) : ℚ) ≤ 2^D * (clockBand N).card := by
    exact_mod_cast he
  exact (add_prices (U:=U) (J:=120)
    (fun t ht => lt_trans (by decide : 0 < 4) (hU t ht).2.1)
    (fun t ht => (hU t ht).1)).trans (mul_le_mul_of_nonneg_left hu (by positivity))

theorem bound {m : ℚ} {n W : ℕ}
    (h : 6 * (n:ℚ) * m ≤ 5 * 2^J * (2^D * W : ℚ))
    (hc : 5 ≤ 6 * (2^L : ℚ) * m) (hp : J + D + L ≤ P) :
    n ≤ 2^P * W := by
  have he : (5:ℚ) * n ≤ 5 * (2^P * W : ℚ) := by
    calc
      _ ≤ 6 * (2^L : ℚ) * m * n := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (2:ℚ)^L * (6*n*m) := by ring
      _ ≤ (2:ℚ)^L * (5*2^J*(2^D*W)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 5 * (2^(J+D+L)*W : ℚ) := by rw [pow_add, pow_add]; ring
      _ ≤ _ := by gcongr; norm_num
  exact_mod_cast le_of_mul_le_mul_left he (by norm_num : (0:ℚ) < 5)

#print axioms fibres
#print axioms add_prices
#print axioms estimate
#print axioms bound

end CollatzLocal.Narrow.Rise.Pool
end
