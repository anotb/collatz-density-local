module
public import TritCubeTableCheck

/-!
# Exact cubic comparison for arbitrary ternary units

The table records four trits of the volumes and three trits of the
splits. Extending the mark inequality requires reducing the mark's
child only when the mark is legal, so natural subtraction is exact.
The prices use scale 10^12.
-/

@[expose] public section
namespace CollatzLocal.TritCube

theorem vol_period (a b u : Nat) : vol a b (u%81) = vol a b u := by
  simp [vol]

theorem split_period (a b z u : Nat) : split a b z (u%27) = split a b z u := by
  simp [split]

private theorem split_period81 (a b z u : Nat) : split a b z (u%81) = split a b z u := by
  unfold split
  rw [show (u%81)%27 = u%27 by omega]

theorem skip_period (a b z u : Nat) : skip a b z (u%81) = skip a b z u := by
  unfold skip vol split
  rw [show 2*(u%81)%81 = 2*u%81 by omega, show 2*(u%81)%27 = 2*u%27 by omega]

theorem mark_period (a b z u : Nat) : mark a b z (u%81) = mark a b z u := by
  unfold mark
  rw [show (u%81)%9 = u%9 by omega]
  split
  · unfold split
    rw [show (2*(u%81)-1)/3%27 = (2*u-1)/3%27 by omega]
  · rfl

private theorem bounds {a b z u : Nat} (ha : a < 8) (hb : b < 8) (hz : z < 8)
    (hu : u%3 ≠ 0) :
    (((minVol ≤ vol a b u ∧ vol a b u ≤ 8 * minVol) ∧ split a b z u ≤ vol a b u) ∧
     price z * vol b z u ≤ 10^12 * (skip a b z u + 3 * mark a b z u)) ∧
     85 * price z * vol b z u ≤ 1000 * 10^12 * skip a b z u := by
  have hx : scan (row a) 8 = true :=
    @scan_at (fun c => scan (row c) 8) 8 a allChecks ha
  have hs : row a b = true := @scan_at (row a) 8 b hx hb
  have ht : scan (check a b z) 81 = true :=
    @scan_at (fun t => scan (check a b t) 81) 8 z hs hz
  have hr : check a b z (u%81) = true :=
    @scan_at (check a b z) 81 (u%81) ht (Nat.mod_lt u (by decide))
  have hn : (u%81)%3 ≠ 0 := by omega
  simp only [check, ite_eq_right hn, Bool.and_eq_true, decide_eq_true_eq, vol_period,
    split_period81, skip_period, mark_period] at hr
  exact hr

theorem vol_bounds {a b u : Nat} (ha : a < 8) (hb : b < 8) (hu : u%3 ≠ 0) :
    0 < minVol ∧ minVol ≤ vol a b u ∧ vol a b u ≤ 8*minVol :=
  ⟨minVol_pos,(bounds ha hb (by decide : 0 < 8) hu).1.1.1⟩

theorem split_le {a b z u : Nat} (ha : a < 8) (hb : b < 8) (hz : z < 8) (hu : u%3 ≠ 0) :
    split a b z u ≤ vol a b u :=
  (bounds ha hb hz hu).1.1.2

theorem price_le {a b z u : Nat} (ha : a < 8) (hb : b < 8) (hz : z < 8) (hu : u%3 ≠ 0) :
    price z * vol b z u ≤ 10^12 * (skip a b z u + 3 * mark a b z u) :=
  (bounds ha hb hz hu).1.2

theorem cap_le {a b z u : Nat} (ha : a < 8) (hb : b < 8) (hz : z < 8) (hu : u%3 ≠ 0) :
    85 * price z * vol b z u ≤ 1000 * 10^12 * skip a b z u :=
  (bounds ha hb hz hu).2

#print axioms vol_bounds
#print axioms split_le
#print axioms price_le
#print axioms cap_le
end CollatzLocal.TritCube
end
