module

public import Level.Descent.Thresholds.Flag
public import Level.Descent.Thresholds.Window
public import Level.Descent.Thresholds.Slices

/-! After removing the small exceptional set a final record obeys both time constraints. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

def Source (x : ℕ) : Prop :=
  Odd x ∧ 2 ^ 218000 ≤ x ∧ x < 2 ^ 238000 ∧ ∀ i, 128 ≤ advance x i

def Arrival (x t : ℕ) : Prop :=
  t < 2230000 ∧ Pinned (advance x t) t x ∧ advance x t < 2 ^ 1101 ∧
  advance x t % 3 ≠ 0 ∧ Steep 27 43 (advance x t) ∧
  ∀ R, 2 ^ R ≤ advance x t → Window x t R

variable {x : ℕ}

theorem source_pin (hx : Source x) {t : ℕ} (ht : Low 27 43 x t) :
    Pinned (advance x t) t x :=
  ⟨hx.1,hx.2.1,hx.2.2.1,ht.mild (by decide) (by decide),gain_le _ _,
    ht.offset (by decide) (by decide)⟩

theorem unflagged (hx : Source x) (hn : ¬Alert x)
    {t : ℕ} (ht : Low 27 43 x t) (hb : t < 2230000) :
    ¬Flag (advance x t) :=
  fun h => hn ⟨t,hb,hx.2.2.2 _,h,source_pin hx ht⟩

theorem order {i j : ℕ} (hi : Low 27 43 x i) (sj : Steep 27 43 (advance x j)) :
    i ≤ j := by
  by_contra! lt
  exact (hi.left lt.le).not_gt (sj (i - j) (i - j) (by omega) le_rfl)

theorem rank_upper {n y : ℕ} (h : Nat.log 2 y < n) : y < 2 ^ n :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le (Nat.pow_le_pow_right (by decide) h)

theorem final_record (hx : Source x) (hn : ¬Alert x) : ∃ t, Arrival x t := by
  have large := hx.2.2.2
  obtain ⟨i, hi, si⟩ := last_cut x large (p := 8) (q := 15) (by decide) (by decide)
  have ea := hi.elapsed (by decide) (by decide) (Nat.zero_le i)
    (H := 238000) hx.2.2.1 (room_rank (large i))
  have ai : i < 2230000 := by omega
  have li : advance x i < 2 ^ 21000 := by
    by_contra! h
    exact unflagged hx hn (increase hi (by decide) (by decide)) ai (.inl ⟨h,si⟩)
  have ls := rank_small (large i) li
  obtain ⟨j, hj, sj⟩ := last_cut x large (p := 3) (q := 5) (by decide) (by decide)
  have ij : i ≤ j := by
    by_contra! lt
    have := sj (i - j) (i - j) (by omega) le_rfl
    have := hi.left lt.le
    omega
  have eb := hj.elapsed (by decide) (by decide) ij
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (room_rank (large j))
  have aj : j < 2230000 := by omega
  have lj : advance x j < 2 ^ 2100 := by
    by_contra! h
    exact unflagged hx hn (increase hj (by decide) (by decide)) aj (.inr (.inl ⟨h,sj⟩))
  have lt := rank_small (large j) lj
  obtain ⟨t, ht, st⟩ := last_cut x large (p := 27) (q := 43) (by decide) (by decide)
  have jt := order (increase hj (by decide) (by decide)) st
  have ec := ht.elapsed (by decide) (by decide) jt
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (room_rank (large t))
  have at' : t < 2230000 := by omega
  obtain ⟨u, hu, su⟩ := last_cut x large (p := 8) (q := 13) (by decide) (by decide)
  have ut := order (increase hu (by decide) (by decide)) st
  have lu : advance x u < 2 ^ 1100 := by
    by_contra! h
    exact unflagged hx hn (increase hu (by decide) (by decide)) (by omega)
      (.inr (.inr (.inl ⟨h,su⟩)))
  have lv : advance x t < 2 ^ 1101 := by
    have hh := (no_rise ht ut (large t)).trans (rank_small (large u) lu)
    exact rank_upper (Nat.succ_le_succ hh)
  have pos : 0 < t := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at lv
    exact lv.not_ge ((show (2 : ℕ) ^ 1101 ≤ 2 ^ 218000 by decide +kernel).trans hx.2.1)
  have ctl : Controlled x t := by
    intro k hk hl
    by_contra bad
    have hh := rank_small (show 128 ≤ advance x 0 from large 0)
      (show advance x 0 < 2 ^ 238000 from hx.2.2.1)
    have hv := no_rise hl (Nat.zero_le _) (large k)
    exact unflagged hx hn hl (by omega) (.inr (.inr (.inr ⟨hv.trans hh,bad⟩)))
  exact ⟨t,at',source_pin hx ht,lv,unit_cut hx.1 pos,st,
    fun _ => clock_window large hx.2.2.1 jt ut hj hu ht lj lu ctl⟩

end CollatzLocal.Descent.Record
end
