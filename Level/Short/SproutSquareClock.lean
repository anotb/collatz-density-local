module

public import Level.Family.Sprout
import all Level.Family.SproutLand
import CollatzPosDens.Maps.SyracuseOfInverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Clocks with a shifted height

For an inverse letter e ≥ 2, the height x − 1 grows by at least
2^e / 3. A letter e ≥ 3 followed by the letter 1 also preserves this
bound over the pair. Starting at 5 leaves two spare halvings for the
cost of the first step from 1.
-/

@[expose] public section
namespace CollatzLocal.Sprout.Square

open CollatzLocal.Five CollatzPosDens FourRoute Finset

structure Letter (x e y : ℕ) : Prop where
  large : 2 ≤ e
  eqn : 3 * y + 1 = 2 ^ e * x

/-- Conditions for one further inverse step with exponent 1. -/
abbrev Extra (e y : ℕ) : Prop := 3 ≤ e ∧ 2 * y % 3 = 1 ∧ ¬ 3 ∣ 2 * y / 3

def Paced (x : ℕ) : Prop :=
  1 < x ∧ Odd x ∧ ∃ r E : ℕ, Trace 1 x r E ∧ 2 * r + 2 ≤ E ∧
    2 ^ E ≤ 2 * 3 ^ r * (x - 1)

variable {x e y z f N : ℕ}

theorem paced_five : Paced 5 := by
  have h : Odd 5 := Nat.odd_iff.mpr (by decide)
  exact ⟨by decide, h, 1, 4, (Trace.refl (by decide : 0 < 1)).letter
    (d := 4) (by decide) h (by decide), by decide, by decide⟩

theorem Letter.odd (s : Letter x e y) : Odd y := by
  have he := s.large
  have h : Even (2 ^ e * x) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
  rw [← s.eqn] at h
  obtain ⟨a, ha⟩ := h
  rw [Nat.odd_iff]
  omega

theorem Letter.parent (s : Letter x e y) (hx : Odd x) : collatzAccel y = x :=
  collatzAccel_eq_of_three_mul_add_one_eq s.eqn hx

theorem Letter.grows (s : Letter x e y) (hx : 1 < x) : x < y := by
  have h : 4 * x ≤ 2 ^ e * x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) s.large)
  rw [← s.eqn] at h
  omega

theorem Letter.ordered (s : Letter x e y) (t : Letter x f z) (hx : 1 < x) (hef : e < f) :
    y < z := by
  have h := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) hef)
    (show 0 < x by omega)
  rw [← s.eqn, ← t.eqn] at h
  omega

theorem extra_eqn (h : Extra e y) : 3 * (2 * y / 3) + 1 = 2 ^ 1 * y := by
  have := h.2.1
  omega

theorem extra_odd (h : Extra e y) : Odd (2 * y / 3) := by
  have := extra_eqn h
  rw [Nat.odd_iff]
  omega

theorem extra_parent (h : Extra e y) (hy : Odd y) : collatzAccel (2 * y / 3) = y :=
  collatzAccel_eq_of_three_mul_add_one_eq (extra_eqn h) hy

theorem Letter.pair_eqn (s : Letter x e y) (h : Extra e y) :
    9 * (2 * y / 3) + 5 = 2 ^ (e + 1) * x := by
  rw [pow_succ', mul_assoc, ← s.eqn]
  have := extra_eqn h
  omega

theorem Letter.pair_grows (s : Letter x e y) (hx : 1 < x) (h : Extra e y) :
    x < 2 * y / 3 := by
  have h₁ : 16 * x ≤ 2 ^ (e + 1) * x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ h.1))
  rw [← s.pair_eqn h] at h₁
  omega

private theorem extend {p F : ℕ} (hx : Paced x) (hy : 1 < y) (ho : Odd y)
    (ht : Trace x y p F) (hF : 2 * p ≤ F) (hg : 2 ^ F * (x - 1) ≤ 3 ^ p * (y - 1)) :
    Paced y := by
  obtain ⟨_, _, r, E, t, hE, hb⟩ := hx
  refine ⟨hy, ho, r + p, E + F, t.trans ht, by omega, ?_⟩
  calc
    2 ^ (E + F) = 2 ^ E * 2 ^ F := pow_add _ _ _
    _ ≤ (2 * 3 ^ r * (x - 1)) * 2 ^ F := Nat.mul_le_mul_right _ hb
    _ = 2 * 3 ^ r * (2 ^ F * (x - 1)) := by rw [mul_assoc, mul_comm (x - 1)]
    _ ≤ 2 * 3 ^ r * (3 ^ p * (y - 1)) := Nat.mul_le_mul_left _ hg
    _ = _ := by rw [pow_add]; simp only [mul_assoc]

theorem Paced.advance (hx : Paced x) (s : Letter x e y) : Paced y := by
  have h : 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) s.large
  have ht : Trace x y 1 e := by
    simpa only [Nat.zero_add] using (Trace.refl hx.2.1.pos).letter (d := e)
      (by have := s.large; omega) s.odd s.eqn
  apply extend hx (hx.1.trans (s.grows hx.1)) s.odd ht s.large
  rw [Nat.mul_sub, mul_one, ← s.eqn]
  omega

theorem Paced.pair (hx : Paced x) (s : Letter x e y) (h : Extra e y) :
    Paced (2 * y / 3) := by
  have he := h.1
  have hk : 16 ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.succ_le_succ he)
  have ht : Trace x y 1 e := by
    simpa only [Nat.zero_add] using
      (Trace.refl hx.2.1.pos).letter (d := e) (by omega) s.odd s.eqn
  apply extend hx (hx.1.trans (s.pair_grows hx.1 h)) (extra_odd h)
    (ht.letter (by decide) (extra_odd h) (extra_eqn h)) (by omega)
  rw [Nat.mul_sub, mul_one, ← s.pair_eqn h]
  omega

theorem Paced.mem_band (hx : Paced x) (lo : N < 3 * x) (hi : x < N) :
    x ∈ clockBand N := by
  obtain ⟨hx, ho, r, E, ht, hE, hg⟩ := hx
  have hg' : 2 ^ E ≤ 2 * 3 ^ r * x :=
    hg.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ E)
    (by exact_mod_cast hg' : (2 : ℝ) ^ E ≤ 2 * 3 ^ r * x)
  have hp : (0 : ℝ) < x := by exact_mod_cast ho.pos
  rw [Real.log_mul (by positivity) hp.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hbound : 2 * (r : ℝ) + 2 ≤ E := by exact_mod_cast hE
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have htwo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (by linarith only [hr, hbound] : 0 ≤ (E : ℝ) - 1)
  have hthree := mul_le_mul_of_nonneg_left Real.log_three_lt_d9.le hr
  refine mem_filter.mpr ⟨mem_range.mpr hi, lo, ho, ⟨r + E, Nat.le_floor ?_, ht.ordinary⟩,
    ⟨r, Nat.le_floor ?_, ht.accel odd_one ho⟩⟩
  · rw [Nat.cast_add]
    linarith only [hlog, htwo, hthree, hbound, hr]
  · linarith only [hlog, htwo, hthree, hbound, hr]

theorem paced_pos (hx : Paced x) (hu : ¬ 3 ∣ x) (hN : 2 ^ 9 * x ≤ N) :
    0 < (branch N x).card := by
  obtain ⟨E, hE, hl, hh⟩ := scale hx.2.1.pos hN
  obtain ⟨e, f, a, b, rfl, ha, hb⟩ := two_letters hu hE
  obtain ⟨h₁, h₂⟩ := inside hx.2.1.pos ha hb hl hh
  have hp := hx.advance (e := e) (y := a) ⟨le_trans (by decide) ha.large, ha.eqn⟩
  have hq := hp.advance (e := f) (y := b) ⟨le_trans (by decide) hb.large, hb.eqn⟩
  exact card_pos.mpr ⟨b, mem_branch.mpr ⟨hq.mem_band h₁ h₂, 2,
    ((Hit.self b).extend hb ha.odd).extend ha hx.2.1⟩⟩

end CollatzLocal.Sprout.Square
end
