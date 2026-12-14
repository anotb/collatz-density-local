module

public import Level.Count.Lift.LiftRound
public import Level.Count.Lift.LiftData

/-!
# The 600 to 2400 trit transfer

The input deficit is rounded down in units of 1/256 bit and capped at 21
bits. Both integer inequalities are checked on every one of the 5377 possible
indices, including the zero and saturated cases.
-/

@[expose] public section
namespace CollatzLocal.Narrow

/-- The `z`-th upper witness. A full bit halves the numerator, rounded up. -/
def liftUpper (z : ℕ) : ℕ :=
  let root := (liftRoots >>> (52 * (z % 256))) % 2 ^ 52
  let scale := 2 ^ (z / 256)
  (root + scale - 1) / scale

/-- The certified output in units of 1/256 bit, for an index from 0 to 5376. -/
def liftAt (z : ℕ) : ℕ := (liftValues >>> (12 * z)) % 4096

/-- Transfer the deficit, with input and output in units of 1/65536 bit. -/
def liftValue (x : ℕ) : ℕ := 256 * liftAt (min 5376 (x / 256))

private def checkAt (z : ℕ) : Bool :=
  let u := liftUpper z
  decide ((2 ^ 51) ^ 256 ≤ u ^ 256 * 2 ^ z ∧
    (511 * u + 2 ^ 51) ^ 256 * 2 ^ liftAt z ≤ (2 ^ 51 * 512) ^ 256)

private def allBefore (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBefore p n

private theorem allBefore_spec {p : ℕ → Bool} {n i : ℕ}
    (h : allBefore p n = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBefore, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hlt
    · exact h.1
    exact ih h.2 hlt

set_option maxHeartbeats 5000000 in
private theorem lift_checked :
    allBefore (fun j => allBefore (fun r => checkAt (256 * j + r)) 256) 21 = true ∧
      checkAt 5376 = true := by
  decide +kernel

private theorem checkAt_spec (z : ℕ) (hz : z ≤ 5376) : checkAt z = true := by
  rcases hz.eq_or_lt with rfl | hlt
  · exact lift_checked.2
  have p := allBefore_spec lift_checked.1 (show z / 256 < 21 by omega)
  have r := allBefore_spec p (show z % 256 < 256 by omega)
  change checkAt (256 * (z / 256) + z % 256) = true at r
  rwa [Nat.div_add_mod] at r

theorem liftValue_check (x : ℕ) :
    let z := min 5376 (x / 256)
    LiftCheck 512 x (liftValue x) z (liftUpper z) (liftAt z) := by
  intro z
  have h := checkAt_spec z (min_le_left _ _)
  simp only [checkAt, decide_eq_true_eq] at h
  exact ⟨by unfold z; omega, le_rfl, h⟩

variable {G F : Finset ℕ} {q s R C C' x y : ℕ}

theorem Deficit.liftValue (h : Deficit G q R C x) (hq : 0 < q)
    (loss : LiftLoss G F q s 512) : Deficit F (q + s) R C (Narrow.liftValue x) :=
  h.lift hq (by decide : 0 < 512) loss (liftValue_check x)

/-- A fine row may use any coarse row with the same odd cost and no greater
halving budget. This includes the capped coarse index for budgets above 520. -/
theorem Deficit.lift600 (h : Deficit G 600 R C x) (loss : LiftLoss G F 600 1800 512)
    (hC : C ≤ C') (hy : y ≤ Narrow.liftValue x) : Deficit F 2400 R C' y :=
  (h.liftValue (by decide) loss).mono (by decide) hC hy

end CollatzLocal.Narrow
end
