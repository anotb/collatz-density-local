module

public import Level.Count.Power.PowerGuardFace
public import Level.Count.Arc.ArcGrid

/-!
# Binomial interpolation between unmarked skip checks

After removing r bits from a frequency at skip u+r, the remaining
frequency is at skip u. Its angle has changed by the factor 3^j/2^r,
where j is the number of ones removed. If this factor is at most one
the discounted check still applies. The remaining counts use the
original induction budget. The finite test keeps each depth separate.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Bridge
open Finset CollatzPosDens Five Five.Marked PowerLocal PowerGuard

def scale : ℕ := 2 ^ 28

/-- Upward quotient for C(s-j)/C(s) in units of 2⁻²⁸. -/
def ticket (s j : ℕ) : ℕ :=
  let p := profile s
  let q := profile (s - j)
  let d := p.d * q.n
  (q.d * (scale * p.n) + d - 1) / d

def bill (r δ j : ℕ) : ℕ := if (3 : ℕ) ^ j ≤ 2 ^ r then δ else 1000

def bin (r j : ℕ) : ℕ := r.factorial / (j.factorial * (r - j).factorial)

def row (r δ s : ℕ) : Bool :=
  decide (Orbit.acc (fun j => bin r j * (bill r δ j * ticket s j)) (r + 1) <
    2 ^ r * 1000 * scale)

def first (v : ℕ) : ℕ := (200 * (v + 10) + 316) / 317

/-- All admissible conductors at the displaced skip. -/
def Grid (u r δ : ℕ) : Prop :=
  22 + r ≤ first (u + r) ∧
    Swap.checkRange (row r δ) (first (u + r)) (146 - first (u + r)) = true

instance (u r δ : ℕ) : Decidable (Grid u r δ) := by unfold Grid; infer_instance

def AnchorOn (Q : ℕ → ℤ → Prop) (u δ : ℕ) : Prop :=
  ∀ s a B, Trial s u a B → s ≤ 145 → Q s a →
    (2 : ℝ) ^ u * a / 3 ^ s ≤ 3 / 32 →
    ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ ≤
      (δ : ℝ) / 1000 * C s * B

def Anchor (u δ : ℕ) : Prop := AnchorOn (fun _ a => 128 ≤ a) u δ

/-- The extra two levels cover all the discounted continuations in a gap of twelve. -/
def FullAnchor (u δ : ℕ) : Prop :=
  AnchorOn (fun s a => 128 ≤ a ∨ 4 * (270+u) < 9 * (s+46)) u δ

variable {s u r δ j : ℕ} {a : ℤ} {B : ℝ}

private theorem ticket_ge {n d : ℕ} (hd : 0 < d) :
    n ≤ (n + d - 1) / d * d := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((n + d - 1) / d))
  rw [Nat.succ_mul] at h
  omega

theorem ticket_bound (hs : s ≤ 145) (j : ℕ) :
    C (s - j) ≤ (ticket s j : ℝ) / scale * C s := by
  have ht : s ≤ 190 := by omega
  have hj : s - j ≤ 190 := by omega
  have h : (profile (s - j)).d * (scale * (profile s).n) ≤
      ticket s j * (profile s).d * (profile (s-j)).n := by
    rw [mul_assoc (ticket s j)]
    exact ticket_ge (Nat.mul_pos (profile_spec ht).1 (profile_num hj))
  have hK : 0 < scale := by decide
  rw [C_eq hj, C_eq ht, div_mul_div_comm,
    div_le_div_iff₀ (Nat.cast_pos.mpr (profile_num hj))
      (mul_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr (profile_num ht)))]
  exact_mod_cast h

private theorem bill_eq (r δ j : ℕ) :
    (if (3 : ℕ) ^ j ≤ 2 ^ r then (δ : ℝ) / 1000 else 1) = (bill r δ j : ℝ) / 1000 := by
  unfold bill
  split <;> norm_num

theorem row_bound (hs : s ≤ 145) (hc : row r δ s = true) :
    gridPrice C s r ((δ : ℝ) / 1000) < C s := by
  rw [row, decide_eq_true_eq, Orbit.acc_eq] at hc
  have he : ((∑ j ∈ range (r + 1), bin r j * (bill r δ j * ticket s j) : ℕ) : ℝ) <
      2 ^ r * 1000 * (scale : ℝ) := by exact_mod_cast hc
  have hscale : 0 < (scale : ℝ) := Nat.cast_pos.mpr (by decide : 0 < scale)
  have ht := (div_lt_one (by positivity : (0 : ℝ) < 2 ^ r * 1000 * scale)).mpr he
  refine lt_of_le_of_lt ?_ (mul_lt_of_lt_one_left (C_pos s) ht)
  rw [gridPrice, Nat.cast_sum, sum_div, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hbi : bin r i = r.choose i :=
    (Nat.choose_eq_factorial_div_factorial (mem_range_succ_iff.mp hi)).symm
  rw [hbi, bill_eq, Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ticket_bound hs i) (by positivity : (0 : ℝ) ≤ bill r δ i / (1000 : ℝ)))
      (by positivity : (0 : ℝ) ≤ r.choose i / (2 : ℝ) ^ r)).trans_eq ?_
  ring

theorem Grid.valid (g : Grid u r δ) (hs : s ≤ 145) (hd : first (u+r) ≤ s) :
    22 + r ≤ s ∧ gridPrice C s r ((δ : ℝ) / 1000) < C s := by
  exact ⟨g.1.trans hd, row_bound hs (Swap.checkRange_sound g.2 hd (by omega))⟩

theorem first_le (ha : 128 ≤ a) (ht : (2 : ℝ)^u * a / 3^s ≤ 3/32)
    (hs : 22 ≤ s) : first u ≤ s := by
  have h : (2 : ℝ) ^ (u + 10) ≤ 3 ^ s := by
    have ha' : (128 : ℝ) ≤ a := by exact_mod_cast ha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at ht
    rw [pow_add]
    linarith only [ht, mul_le_mul_of_nonneg_left ha' (show (0 : ℝ) ≤ 2 ^ u by positivity),
      show (0 : ℝ) ≤ 3 ^ s by positivity]
  have hh : (2 : ℤ) ^ (u + 10) * |1| ≤ 3 ^ s := by
    rw [abs_one, mul_one]
    exact_mod_cast h
  have hx := (Swap.s0_le_iff.mp (Swap.s0_centered (by omega : 15 ≤ s)
    (by decide : Odd (1 : ℤ)) hh)).2
  unfold first
  omega

private theorem angle (ha : 0 < a) (hj : j ≤ s) (hg : (3 : ℕ) ^ j ≤ 2 ^ r) :
    (2 : ℝ) ^ u * a / 3 ^ (s - j) ≤ 2 ^ (u + r) * (a : ℝ) / 3 ^ s := by
  have hg' : (3 : ℝ) ^ j ≤ 2 ^ r := by exact_mod_cast hg
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (3 : ℝ) ^ s = 3 ^ (s - j) * 3 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [he, pow_add]
  calc
    _ = ((2 : ℝ) ^ u * a * 3 ^ (s - j)) * 3 ^ j := by ring
    _ ≤ ((2 : ℝ) ^ u * a * 3 ^ (s - j)) * 2 ^ r := mul_le_mul_of_nonneg_left hg' (by positivity)
    _ = _ := by ring

theorem interpolate_on {Q : ℕ → ℤ → Prop} (h : AnchorOn Q u δ)
    (hg : Grid u r δ) (e : Trial s (u + r) a B) (hs : s ≤ 145)
    (hd : first (u + r) ≤ s) (hq : ∀ j ≤ r, (3 : ℕ) ^ j ≤ 2 ^ r → Q (s - j) a)
    (ht : (2 : ℝ) ^ (u + r) * a / 3 ^ s ≤ 3 / 32) :
    ‖refLawDft s (2 ^ (u + r) * (a : ResidueGroup s))‖ < C s * B := by
  obtain ⟨hr, hp⟩ := hg.valid hs hd
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hp e.budget.pos)
  rw [← dft_one]
  refine (norm_dft_le s r _ unmarked_bounded).trans ?_
  rw [gridPrice, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hir := mem_range_succ_iff.mp hi
  have his : i < s := by omega
  rw [mul_assoc, unmarked_price r his]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change ‖refLawDft (s - i) (gridFreq (2 ^ (u + r) * (a : ResidueGroup s)) r i)‖ ≤ _
  rw [grid_freq]
  have hu : IsUnit (a : ResidueGroup (s - i)) := by
    simpa only [map_intCast] using e.unit.map (residueReduction (Nat.sub_le s i))
  split
  next he =>
    have f : Trial (s - i) u a B :=
      ⟨by omega, by omega, e.pos, e.odd, grid_center his.le e.center he, hu,
        e.budget.restrict (Nat.sub_le _ _)⟩
    exact h _ _ _ f (by omega) (hq i hir he) ((angle e.pos his.le he).trans ht)
  next =>
    rw [one_mul]
    exact e.budget.2 _ (Nat.sub_le _ _) _ (((isUnit_two_residueGroup _).pow u).mul hu)

theorem interpolate (h : Anchor u δ) (hg : Grid u r δ)
    (e : Trial s (u + r) a B) (hs : s ≤ 145) (ha : 128 ≤ a)
    (ht : (2 : ℝ) ^ (u + r) * a / 3 ^ s ≤ 3 / 32) :
    ‖refLawDft s (2 ^ (u + r) * (a : ResidueGroup s))‖ < C s * B :=
  interpolate_on h hg e hs (first_le ha ht e.low) (fun _ _ _ => ha) ht

private theorem drift (hr : r ≤ 12) (hj : j ≤ r) (hg : (3 : ℕ) ^ j ≤ 2 ^ r) :
    9 * j ≤ 4 * r + 18 :=
  (show ∀ t ≤ 12, ∀ k ≤ t, (3 : ℕ) ^ k ≤ 2 ^ t → 9 * k ≤ 4 * t + 18 by
    decide +kernel) r hr j hj hg

theorem interpolate_full (h : FullAnchor u δ) (hg : Grid u r δ)
    (hr : r ≤ 12) (hu : u + r ≤ 228) (e : Trial s (u + r) a B) (hs : s ≤ 145)
    (ha : 128 ≤ a ∨ 4 * (270 + u + r) < 9 * (s + 44))
    (ht : (2 : ℝ) ^ (u + r) * a / 3 ^ s ≤ 3 / 32) :
    ‖refLawDft s (2 ^ (u + r) * (a : ResidueGroup s))‖ < C s * B := by
  refine interpolate_on h hg e hs ?_ ?_ ht
  · rcases ha with ha | ha
    · exact first_le ha ht e.low
    unfold first
    omega
  intro i hi hg
  have := drift hr hi hg
  rcases ha with ha | ha
  · exact Or.inl ha
  exact Or.inr (by omega)

end CollatzLocal.Narrow.Bridge
end
