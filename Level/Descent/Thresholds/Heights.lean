module

public import Level.Descent.Thresholds.Prefix

/-! Converting heights into one-sided bounds on the elapsed time and the odd count. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

variable {x i t p q : ℕ}

theorem room_rank {z : ℕ} (hz : 128 ≤ z) :
    2 ^ (Nat.log 2 z - 1) + 47 ≤ z := by
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) ((show 2 ^ 7 ≤ 128 by decide).trans hz)
  have he := Nat.pow_log_le_self 2 (show z ≠ 0 by omega)
  have hg : 47 ≤ (2 : ℕ) ^ (Nat.log 2 z - 1) :=
    (show 47 ≤ (2 : ℕ) ^ 6 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hh' : (2 : ℕ) ^ Nat.log 2 z = 2 ^ (Nat.log 2 z - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

/-- The endpoint at a later cut is at most one octave higher. -/
theorem no_rise (h : Low 27 43 x t) (hi : i ≤ t) (hz : 128 ≤ advance x t) :
    Nat.log 2 (advance x t) ≤ Nat.log 2 (advance x i) + 1 := by
  have hh := h.suffix hi
  have hv := hh.offset (by decide) (by decide)
  rw [← Slide.add, Nat.add_sub_of_le hi] at hv
  have he : advance x t ≤ advance x i + 47 := by
    have hg := mul_le_mul_of_nonneg_right (hh.mild (by decide) (by decide))
      (Nat.cast_nonneg (α := ℝ) (advance x i))
    exact_mod_cast (show (advance x t : ℝ) ≤ advance x i + 47 from by linarith only [hg,hv])
  have hs := room_rank hz
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (advance x i)
  have hp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (show 2 ^ (Nat.log 2 (advance x t) - 1) < 2 ^ (Nat.log 2 (advance x i) + 1) by omega)
  omega

theorem lower (h : Low 27 43 x t) (hi : i ≤ t) (hz : 128 ≤ advance x t) :
    t + 2 * oddCount x i ≤ i + 2 * oddCount x t + Nat.log 2 (advance x i) + 1 := by
  have h' := h.suffix hi
  have hb : 2 ^ 0 + 47 ≤ advance (advance x i) (t-i) := by
    rw [← Slide.add, Nat.add_sub_of_le hi]
    omega
  have hn := clock_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (advance x i))
    hb h' (by decide) (by decide)
  have he := joint x i (t-i)
  rw [Nat.add_sub_of_le hi] at he
  omega

def Shift (x i t c : ℕ) : Prop :=
  2 * oddCount x t + i + c * Nat.log 2 (advance x t) ≤
    2 * oddCount x i + t + c * (Nat.log 2 (advance x i) + 2)

theorem shift5 (ht : Low 3 5 x t) (hi : i ≤ t) (hz : 128 ≤ advance x t) :
    Shift x i t 5 := by
  have he := ht.elapsed (by decide) (by decide) hi
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (room_rank hz)
  have hl := ht i hi
  unfold Shift
  omega

theorem shift10 (ht : Low 8 13 x t) (hi : i ≤ t) (hz : 128 ≤ advance x t) :
    Shift x i t 10 := by
  have he := ht.elapsed (by decide) (by decide) hi
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (room_rank hz)
  have hl := ht i hi
  unfold Shift
  omega

theorem shift54 (ht : Low 27 43 x t) (hi : i ≤ t) (hz : 128 ≤ advance x t) :
    Shift x i t 54 := by
  have he := ht.elapsed (by decide) (by decide) hi
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (room_rank hz)
  have hl := ht i hi
  unfold Shift
  omega

end CollatzLocal.Descent.Record
end
