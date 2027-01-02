module
public import FanTwinReadFee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two higher signs follow from the same and opposite modular shifts. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset Prefix Look Forecast Read
open scoped Classical
set_option maxHeartbeats 1850000

variable {A : Finset ℕ} {r : ℕ → ℕ} {i n k Z J y : ℕ} {a : Item} {u v : Bool}

variable {w : List Bool} {x : ℕ}

private theorem pins (h : x+J = Z + 2^i*num (w ++ [u])) (he : rank (w ++ [u]) = k) :
    pin (i+1) (nextZ i k Z [u]) J = x%2^i + 2^i * bit (digit x i) ∧
    pin (i+1) (nextZ i k Z [!u]) J = x%2^i + 2^i * bit (!(digit x i)) := by
  have hp := (peel (d:=1) (u:=[u]) rfl he h).2
  have hd (b : Bool) := pin_shift (by decide : 1 ≤ 2) hp [b]
  have h0 := hd u
  have h1 := hd (!u)
  simp only [Nat.pow_one,← bit_digit,singleton_shift] at h0 h1
  cases u <;> simp_all only [Bool.xor_false,Bool.xor_true,Bool.not_not,
    Bool.not_false,Bool.not_true,and_self]

theorem share (hx : x ∈ A)
    (h : r x + J = Z + 2^i*num (w ++ [u])) (he : rank (w ++ [u]) = k) :
    seats A r i k Z J (!u) / (seats A r i k Z J false + seats A r i k Z J true) =
      (1 - signedBias A r x i) / 2 := by
  have hp := Nat.mod_lt (r x) (Nat.two_pow_pos i)
  have hc : 0 < Forecast.weight A r i (r x % 2^i) := cohort_pos r hx i
  obtain ⟨hu,hv⟩ := pins h he
  have hw (b : Bool) : seats A r i k Z J b =
      Forecast.weight A r (i+1) (pin (i+1) (nextZ i k Z [b]) J) := rfl
  have hsum : seats A r i k Z J false + seats A r i k Z J true =
      seats A r i k Z J u + seats A r i k Z J (!u) := by
    cases u
    · rfl
    · exact add_comm _ _
  rw [hsum,hw,hw,hu,hv,weight_bias A r hp,weight_bias A r hp,← mul_add]
  have hpair (d : Bool) (a : ℝ) : probBit a d + probBit a (!d) = 1 := by
    rw [probBit,probBit,sg_not_digit]
    ring
  rw [hpair,mul_one,mul_div_cancel_left₀ _ hc.ne',probBit,sg_not_digit,signedBias]
  ring

private theorem pair_digit {p : ℕ} (hp : p < 2^i) (b d : Bool) :
    digit (p + 2^i * (bit b + 2*bit d)) (i+1) = d := by
  rw [digit,Nat.pow_succ,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
    Nat.div_eq_of_lt hp, Nat.zero_add]
  cases b <;> cases d <;> decide

theorem forecasts (A : Finset ℕ) (r : ℕ → ℕ) {x : ℕ} (y : ℕ)
    (h : r x + J = Z + 2^i*num (w ++ [v,u])) (he : rank (w ++ [v,u]) = k) :
    ahead A r i k Z J y u =
      sg (digit (r x) (i+1)) * sg v * z A r (i+1) x * chi (undo y u) ∧
    ahead A r i k Z J y (!u) =
      -(sg (digit (r x) (i+1)) * sg (digit (r x) i) * (-1:ℝ)^rank w) *
      peer A r i x * chi (undo y (!u)) := by
  have hp := Nat.mod_lt (r x) (Nat.two_pow_pos i)
  have hw : (w ++ [v]) ++ [u] = w ++ [v,u] := by simp
  obtain ⟨hu,hv⟩ := pins (w:=w++[v]) (u:=u) (by rw [hw]; exact h) (by rw [hw]; exact he)
    (x:=r x) (i:=i) (J:=J) (Z:=Z) (k:=k)
  have ht := (peel (d:=2) (u:=[v,u]) rfl he h).2
  have h0 := pin_shift (by decide : 2 ≤ 2) ht [false,u]
  have h1 := pin_shift (by decide : 2 ≤ 2) ht [false,!u]
  have hr : k = rank w + bit v + bit u := by
    rw [← he,append_rank,rank,rank,rank,Nat.add_zero,Nat.add_assoc]
  rw [hr,show (2:ℕ)^2 = 4 by decide,bit_pair,same_shift] at h0
  rw [hr,show (2:ℕ)^2 = 4 by decide,bit_pair,other_shift] at h1
  rw [← hr] at h0 h1
  constructor
  · rw [ahead,h0,hu,pair_digit hp,Bool.xor_false,sg_xor_digit,z,digit_step]
  · rw [ahead,h1,hv,pair_digit hp,Bool.xor_false,sg_not_digit,sg_xor_digit,
      sg_xor_digit,sg_parity,peer,Nat.mul_comm (bit _)]
  
#print axioms share
#print axioms forecasts

end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
