module
public import D37DeltaBloomAmber
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.MeltCredit
open Stage Stage.Physical.Clock.Shift.Amber
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open Opening (failures_card)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000
def beginPrice : ℚ := 79405339/(100000000*2^24)
theorem opening_coefficient : (100000000:ℕ)^65536 ≤ 79405339^65536*2^21804 := by decide +kernel

private theorem scale {t n p a b j l : ℕ} (hp : p ≠ 0) (hr : a^p ≤ b^p * 2^j)
    (h : t^p * 2^(j+l*p) ≤ n^p) : t*(a*2^l) ≤ n*b := by
  apply (Nat.pow_le_pow_iff_left hp).mp
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans ?_
  rw [mul_assoc (b^p), ← pow_add, mul_comm (b^p), ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem scaled_card {t n : ℕ} (h : t^65536 * 2^1594668 ≤ n^65536) :
    t*(100000000*2^24) ≤ n*79405339 :=
  scale (l:=24) (by decide : (65536:ℕ) ≠ 0) opening_coefficient h

theorem rational_card {i j m : ℕ} {E : Finset ℕ}
    (hm : 0 < m) (hE : E.card ≤ i + j)
    (hi : i^65536 * 2^1594668 ≤ (3^(m-1))^65536)
    (hj : j^65536 * 2^1594668 ≤ (3^(m-1))^65536) :
    Stage.fraction m E ≤ beginPrice := by
  have v1 := scaled_card hi
  have v2 := scaled_card hj
  clear hi hj
  have v : (3 * E.card) * (100000000*2^24) ≤ 79405339 * (2 * 3^m) := by
    rw [show 3^m = (3:ℕ) * 3^(m-1) by rw [← pow_succ', show m-1+1 = m by omega]]
    calc
      _ = 3 * (E.card * (100000000 * 2^24)) := mul_assoc _ _ _
      _ ≤ 3 * ((i+j) * (100000000 * 2^24)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE)
      _ ≤ 3 * (3^(m-1)*79405339 + 3^(m-1)*79405339) := by rw [add_mul]; exact Nat.mul_le_mul_left _ (Nat.add_le_add v1 v2)
      _ = _ := by ring
  unfold Stage.fraction beginPrice
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast v


open Summit
open Opening (route_outside)
open Long (native)
variable {T b p x d : ℕ} {good : ℕ → Prop}

theorem opening
    (h : Cell (native T good) 1560 37 b d)
    (hd : 1594668 ≤ d)
    (hc : 60*37 + 8*b + T = 17757+p) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      Stage.fraction 2091 E ≤ beginPrice ∧ Long.Suffixes p E good := by
  let f := Opening.failures (native T good) 1610 481 (60*37+8*b)
  have h' : Cell (native T good) 1560 37 b 1594668 := Deficit.mono h (by decide) le_rfl hd
  have hsub (i : ℕ) (hi : i < 3) : f i ⊆ range (3^2091) :=
    Opening.failures_sub _ 1610 481 _ (by decide) hi
  refine ⟨f 1 ∪ f 2,union_subset (hsub 1 (by decide)) (hsub 2 (by decide)),?_,?_⟩
  · refine rational_card (by decide)
      ((card_union_le _ _).trans (Nat.add_le_add (failures_card _ 1610 481 _ 1)
        (failures_card _ 1610 481 _ 2))) ?_ ?_
    · exact h' 1 (.inl rfl)
    · exact h' 2 (.inr rfl)
  · rintro y ⟨he,hu,hy⟩
    exact blocks (route_outside _ 1610 481 _ (by decide) hu he) hy hc


#print axioms opening
end CollatzLocal.Narrow.DensityRoute.Port.MeltCredit
end
