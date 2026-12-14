module

public import Level.Descent.Thresholds.Window

/-!
# An upper bound on the excess through the 8/13 minimum

The 8/13 slope costs at most 75/8 units of excess per bit. Keep this
coefficient on the entire argument so that a small deviation at one
cut pays for a larger rank at the next cut.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record.Calendar

open Finset CollatzLocal.Rival CollatzLocal.Slide

variable {x i t d n a b e h v : ℕ}

theorem shift_eight (ht : Low 8 13 x t) (hi : i ≤ t) (hz : 128 ≤ advance x t) :
    8 * (2 * oddCount x t + i) + 75 * Nat.log 2 (advance x t) ≤
      8 * (2 * oddCount x i + t) + 75 * (Nat.log 2 (advance x i) + 2) := by
  have he := ht.elapsed (by decide) (by decide) hi
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (room_rank hz)
  have hh := ht i hi
  omega

theorem shift_final (ht : Low 27 43 x t) (hi : i ≤ t) (hz : 128 ≤ advance x t) :
    41 * (2 * oddCount x t + i) + 2200 * Nat.log 2 (advance x t) ≤
      41 * (2 * oddCount x i + t) + 2200 * (Nat.log 2 (advance x i) + 2) := by
  have he := ht.elapsed (by decide) (by decide) hi
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (room_rank hz)
  have hh := ht i hi
  omega

def Upper (b v : ℕ) : Prop :=
  ∀ {x t : ℕ}, (∀ j, 128 ≤ advance x j) → Low 8 13 x t → Controlled x t →
    Nat.log 2 (advance x t) ≤ 1099 →
    ∀ i ≤ t, Low 27 43 x i → ∀ e, Nat.log 2 (advance x i) ≤ b + e →
      8 * (2 * oddCount x t + i) + 75 * Nat.log 2 (advance x t) ≤
      8 * (2 * oddCount x i + t) + v + 75 * e

theorem upper_begin : Upper 1751 131475 := by
  intro x t large ht _ _ i hi _ e he
  have := shift_eight ht hi (large t)
  omega

private theorem local_rank (hn : n ≤ b + e) (hd : d ≤ n)
    (room : 317 * (b + h) + 800 ≤ 400 * a)
    (hu : 2 * oddCount x n ≤ n + (h + e / 5))
    (hc : 43 * oddCount x d + 27 * n ≤ 43 * oddCount x n + 27 * d)
    (hr : 200 * (Nat.log 2 (advance x d) - 1 + d) ≤ 317 * oddCount x d + 200 * (n + 1)) :
    8 * (2 * oddCount x d) + 75 * (Nat.log 2 (advance x d) - a) ≤
      8 * d + 8 * h + 75 * e := by
  have hl : 13 * (2 * oddCount x d) + 3 * n ≤
      16 * d + 13 * (h + e / 5) := by omega
  have hp : 128 * (2 * oddCount x d) + 1200 * Nat.log 2 (advance x d) ≤
      128 * d + 951 * n + 1079 * (h + e / 5) + 2400 := by omega
  omega

theorem upper_step (hv : Upper a v) (sq : 92 * (b + 4) ≤ h ^ 2) (hh : 230 ≤ h)
    (room : 317 * (b + h) + 800 ≤ 400 * a) (htop : 75 * 1099 ≤ v) :
    Upper b (v + 8 * h) := by
  intro x t large ht hc bound i hi hl e he
  let n := Nat.log 2 (advance x i)
  have hn : n ≤ b + e := he
  have hs : 92 * n ≤ (h + e / 5) ^ 2 := by
    have hw : n ≤ b + 4 + 5 * (e / 5) := by omega
    nlinarith only [hw, sq, Nat.mul_le_mul_right (e / 5) hh, Nat.zero_le ((e / 5)^2)]
  have hu := hc i hi hl
  rcases le_total (t-i) n with hd | hd
  · have hm := (hu _ hd _ hs).1
    have hj := joint x i (t-i)
    rw [Nat.add_sub_of_le hi] at hj
    omega
  obtain ⟨d, hdn, hld, hval⟩ := choose_prefix (advance x i) n
  have hrun : i+d ≤ t := by omega
  have high : 128 ≤ advance (advance x i) d := by rw [← Slide.add]; exact large _
  have hcast := clock_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (advance x i))
    (room_rank high) hld (by decide) (by decide)
  have hc' := local_rank hn hdn room (hu n le_rfl _ hs).1 hval hcast
  rw [← Slide.add] at hc'
  have htail := hv large ht hc bound (i+d) hrun (extend hl hld)
    (Nat.log 2 (advance x (i+d)) - a) (by omega)
  rw [joint] at htail
  omega

end CollatzLocal.Descent.Record.Calendar
end
