module

public import Level.Descent.Thresholds.CalendarSchedule
public import Level.Descent.Thresholds.Final
public import Level.Descent.Thresholds.Span

/-!
# The excess interval at the last 27/43 minimum

The negative bound uses the first minimum after a full block. The
positive bound switches at the last 8/13 minimum and retains its rank
until the two estimates are added.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record.Calendar

open Finset CollatzLocal.Rival CollatzLocal.Slide

variable {x t u R : ℕ}

/-- Number of consecutive values of the signed deviation, using the lower
rank bound R for the terminal receiver. -/
def width (R : ℕ) := 33590 + (622 - R) + (38965186 - 17600 * R) / 328

def firstDate (R : ℕ) := 19711 - (622 - R)

structure Arrival (x t : ℕ) : Prop where
  old : Record.Arrival x t
  low : Low 27 43 x t
  early : t ≤ 2 * oddCount x t + 33589 + (622 - Nat.log 2 (advance x t))
  late : 328 * (2 * oddCount x t) + 17600 * Nat.log 2 (advance x t) ≤
    328 * t + 38965186

theorem Arrival.interval (h : Arrival x t) (hr : 2 ^ R ≤ advance x t) :
    dev x t ∈ Ico (firstDate R) (firstDate R + width R) := by
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
  have he := h.early
  have hu := h.late
  rw [mem_Ico]
  unfold dev firstDate width
  omega

theorem final_record (hx : Source x) (hn : ¬Alert x) : ∃ t, Arrival x t := by
  have large := hx.2.2.2
  obtain ⟨t₀, hold⟩ := Record.final_record hx hn
  obtain ⟨t, ht, st⟩ := last_cut x large (p := 27) (q := 43) (by decide) (by decide)
  have htime : t < 2230000 := lt_of_le_of_lt (order ht hold.2.2.2.2.1) hold.1
  obtain ⟨u, hu, su⟩ := last_cut x large (p := 8) (q := 13) (by decide) (by decide)
  have ut := order (increase hu (by decide) (by decide)) st
  have lu : advance x u < 2 ^ 1100 := by
    by_contra! h
    exact unflagged hx hn (increase hu (by decide) (by decide)) (by omega)
      (.inr (.inr (.inl ⟨h,su⟩)))
  have ru : Nat.log 2 (advance x u) ≤ 1099 := by
    have := rank_small (large u) lu
    omega
  have rt := no_rise ht ut (large t)
  have lv : advance x t < 2 ^ 1101 := rank_upper (by omega)
  have pos : 0 < t := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at lv
    exact lv.not_ge ((show (2 : ℕ) ^ 1101 ≤ 2 ^ 218000 by decide +kernel).trans hx.2.1)
  have hstart := rank_small (large 0) (show advance x 0 < 2 ^ 238000 from hx.2.2.1)
  have ctl : Controlled x t := by
    intro k hk hl
    by_contra bad
    have hv := no_rise hl (Nat.zero_le _) (large k)
    exact unflagged hx hn hl (by omega) (.inr (.inr (.inr ⟨hv.trans hstart,bad⟩)))
  have ctl' : Controlled x u := fun k hk => ctl k (hk.trans ut)
  have hzero : oddCount x 0 = 0 := rfl
  have he := full_lower large ht ctl 0 (Nat.zero_le _) (low_zero _ _ _) 0 (by omega)
  have hp := full_upper large hu ctl' ru 0 (Nat.zero_le _) (low_zero _ _ _) 0 (by omega)
  have hq := shift_final ht ut (large t)
  have hb : 328 * (2 * oddCount x t) + 17600 * Nat.log 2 (advance x t) ≤
      328 * t + 38965186 := by omega
  refine ⟨t, ⟨htime, source_pin hx ht, lv, unit_cut hx.1 pos, st, ?_⟩, ht, ?_, hb⟩
  · intro R hr
    have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
    unfold Window
    omega
  omega

theorem widths : width 490 = 126225 ∧ width 600 = 120213 ∧ width 636 = 118259 := by
  decide

end CollatzLocal.Descent.Record.Calendar
end
