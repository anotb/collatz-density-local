module

public import Level.FixedTime.Word
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum


/-!
# Four more odd letters at the first legal crossing

The argument begins immediately before the one of the least legal
crossing exponent. Its source is 2 modulo 3. Five ternary digits
determine the legal continuations having at most five ones, counting
the crossing itself. A tile covers a half-open interval of the rescaled
height by a list of distinct binary words. Every check is over naturals.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Completion

open Finset CollatzPosDens.Level.FixedTime

/-- The weight relative to the canonical single one, in units of 1/4096. -/
def ticket (v : BWord) : ℕ := 3 ^ (ones v - 1) * 2 ^ (13 - v.length)

def legal : BWord → ℕ → Bool
  | [], _ => true
  | false :: v, r => legal v (2 * r)
  | true :: v, r => (2 * r % 3 == 1) && legal v (2 * r / 3)

theorem legal_sound {v : BWord} {r : ℕ} (hl : legal v r = true) (k : ℕ) :
    BValid ((r : ℚ) + 3 ^ ones v * k) v := by
  induction v generalizing r k with
  | nil =>
    exact bvalid_iff_exists_int.mpr ⟨(r : ℤ) + k, by simp [bsrc]⟩
  | cons b v ih =>
    change BValid (bstep b ((r : ℚ) + 3 ^ ones (b :: v) * k)) v
    cases b
    · have ho : ones (false :: v) = ones v := by simp [ones]
      have hx : bstep false ((r : ℚ) + 3 ^ ones (false :: v) * k) =
          ((2 * r : ℕ) : ℚ) + 3 ^ ones v * (↑(2 * k : ℕ) : ℚ) := by
        rw [ho]
        simp only [bstep, Bool.false_eq_true, ↓reduceIte]
        push_cast
        ring
      rw [hx]
      exact ih (r := 2*r) hl (2*k)
    · simp only [legal, Bool.and_eq_true, beq_iff_eq] at hl
      have hv : 2 * r = 3 * (2 * r / 3) + 1 := by omega
      have hv' : 2 * (r : ℚ) = 3 * (↑(2 * r / 3 : ℕ) : ℚ) + 1 := by exact_mod_cast hv
      have ho : ones (true :: v) = ones v + 1 := by simp [ones]
      have hx : bstep true ((r : ℚ) + 3 ^ ones (true :: v) * k) =
          (↑(2 * r / 3 : ℕ) : ℚ) + 3 ^ ones v * (↑(2 * k : ℕ) : ℚ) := by
        rw [ho, pow_succ]
        simp only [bstep, ↓reduceIte]
        push_cast
        linear_combination (1/3 : ℚ) * hv'
      rw [hx]
      exact ih hl.2 (2*k)

theorem legal_lift {v : BWord} {x : ℕ} (hl : legal v (x % 243) = true)
    (ho : ones v ≤ 5) : BValid (x : ℚ) v := by
  obtain ⟨d, hd⟩ := pow_dvd_pow 3 ho
  have he : x = x % 243 + 3 ^ ones v * (d * (x / 243)) := by
    rw [← Nat.mul_assoc, ← hd]
    exact (Nat.mod_add_div x 243).symm
  have hx : (x : ℚ) = ((x % 243 : ℕ) : ℚ) + 3 ^ ones v * (↑(d * (x / 243) : ℕ) : ℚ) := by
    exact_mod_cast he
  rw [hx]
  exact legal_sound hl _

abbrev Tile := ℕ × List BWord
abbrev Sheet := List Tile

def passes (r l u : ℕ) (v : BWord) : Bool :=
  legal v r && decide (v.getLast? = some true ∧ 1 ≤ ones v ∧ ones v ≤ 5 ∧
    v.length ≤ 13 ∧ 2 * ones v + 1 ≤ v.length ∧ 2 * ticket v ≤ l ∧ u ≤ 5 * ticket v)

def tile (r l u : ℕ) (ws : List BWord) : Bool :=
  decide ws.Nodup && decide (573 ≤ (ws.map ticket).sum) && ws.all (passes r l u)

def sheet (r l : ℕ) : Sheet → Bool
  | [] => decide (1280 ≤ l)
  | (u, ws) :: rest => tile r l u ws && sheet r u rest

def table (a : ℕ) : List Sheet → Bool
  | [] => decide (81 ≤ a)
  | s :: rest => sheet (3 * a + 2) 320 s && table (a + 1) rest

/-- The real intervals are half-open. This keeps every upper endpoint strict. -/
def Supply (x : ℕ) (b : ℝ) : Prop :=
  ∃ S : Finset BWord, 573 ≤ ∑ v ∈ S, ticket v ∧
    ∀ v ∈ S, BValid (x : ℚ) v ∧ v.getLast? = some true ∧
      1 ≤ ones v ∧ ones v ≤ 5 ∧ v.length ≤ 13 ∧ 2 * ones v + 1 ≤ v.length ∧
      2 * (ticket v : ℝ) ≤ b ∧ b < 5 * (ticket v : ℝ)

private theorem total {ws : List BWord} (h : ws.Nodup) :
    ∑ v ∈ ws.toFinset, ticket v = (ws.map ticket).sum := by
  induction ws with
  | nil => simp
  | cons v ws ih =>
    obtain ⟨hn, hw⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using hn), ih hw, List.map_cons, List.sum_cons]

theorem tile_sound {x l u : ℕ} {ws : List BWord} {b : ℝ}
    (h : tile (x % 243) l u ws = true) (hl : l ≤ b) (hu : b < u) : Supply x b := by
  simp only [tile, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at h
  obtain ⟨hn, hm, hw⟩ := h
  refine ⟨ws.toFinset, by rw [total hn]; exact hm, ?_⟩
  intro v hv
  have hp := hw v (List.mem_toFinset.mp hv)
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hv, he, ho, hi, ha, hc, h₁, h₂⟩ := hp
  exact ⟨legal_lift hv hi, he, ho, hi, ha, hc,
    le_trans (by exact_mod_cast h₁) hl, lt_of_lt_of_le hu (by exact_mod_cast h₂)⟩

theorem sheet_sound {x l : ℕ} {s : Sheet} {b : ℝ}
    (h : sheet (x % 243) l s = true) (hl : l ≤ b) (hu : b < 1280) : Supply x b := by
  induction s generalizing l with
  | nil =>
    simp only [sheet, decide_eq_true_eq] at h
    exact (not_lt.mpr ((show (1280 : ℝ) ≤ l by exact_mod_cast h).trans hl) hu).elim
  | cons p s ih =>
    obtain ⟨u,ws⟩ := p
    simp only [sheet, Bool.and_eq_true] at h
    rcases lt_or_ge b u with hb | hb
    · exact tile_sound h.1 hl hb
    exact ih h.2 hb

theorem table_sound {a q x : ℕ} {s : List Sheet} {b : ℝ}
    (h : table a s = true) (ha : a ≤ q) (hq : q < 81) (he : x % 243 = 3 * q + 2)
    (hl : 320 ≤ b) (hu : b < 1280) : Supply x b := by
  induction s generalizing a with
  | nil =>
    simp only [table, decide_eq_true_eq] at h
    exact (not_le.mpr hq (h.trans ha)).elim
  | cons p s ih =>
    simp only [table, Bool.and_eq_true] at h
    rcases ha.eq_or_lt with heq | hlt
    · apply sheet_sound (s := p) (l := 320) _ (by norm_num; exact hl) hu
      rw [he, ← heq]
      exact h.1
    exact ih h.2 hlt

#print axioms legal_lift
#print axioms table_sound

end CollatzLocal.Narrow.Fourth.Completion
end

