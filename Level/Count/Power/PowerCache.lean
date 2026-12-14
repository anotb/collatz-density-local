module

public import Level.Count.Power.PowerEnergy

/-!
# A compressed checkpoint at twelve steps

The checked data are the first three coefficients at level twelve and
sums of sixteen squared amplitudes at level fifteen. The first table
is compared with the exact integer recurrence. Three further updates
determine the second table. Each orbit window is a sum of 27 entries.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit
open Finset Five

abbrev Packed := ℕ → ℕ → ℕ

def datum (T : Packed) (i j : ℕ) : ℕ :=
  (atNat (T i) (j / 128) >>> (152 * (j % 128))) % 2 ^ 152

def checkpoint (T : Packed) (i j : ℕ) : Pair :=
  let x := datum T i j
  ⟨((x % 2 ^ 76 : ℕ) : ℤ) - 2 ^ 75, ((x >>> 76 : ℕ) : ℤ) - 2 ^ 75⟩

def resume (T : Packed) : ℕ → ℕ → ℕ → Pair
  | 0 => checkpoint T
  | r + 1 => fun i j =>
    let p := fun d t => atNat (fun h => atNat (resume T r h) (t % period (12 + r))) d
    let q := fun t => if i = 0 then Pair.zero else p (i - 1) t
    merge (p i (j + 1)) (q (j + 1)) (p i j) (q j) (packedPhase (address (12 + r) j))

def chunk (T : Packed) (i b : ℕ) : ℕ :=
  acc (fun l => (atNat (resume T 3 i) (16 * b + l)).sq) 16

def rowTest (T : Packed) (i j : ℕ) : Bool :=
  decide (checkpoint T i j = atNat (fastApprox 12 i) j)

def chunkTest (T U : Packed) (i b : ℕ) : Bool := decide (chunk T i b = datum U i b)

def panel (U : Packed) (i b : ℕ) : ℕ :=
  acc (fun r => datum U i ((2 * b + r) % 1024)) 27

def panelTest (U : Packed) (i b : ℕ) : Bool :=
  decide (1001 * panel U i b + 1001000 * 432 * (3 ^ 15 * 1000000) ^ 2 ≤ limit i * scale ^ 2)

def Covers (f : ℕ → Bool) (lo hi : ℕ) : Prop := ∀ j, lo ≤ j → j < hi → f j = true

theorem Holds {f : ℕ → Bool} {lo hi : ℕ} (h : Swap.checkRange f lo (hi - lo) = true) :
    Covers f lo hi := fun _ hl ht => Swap.checkRange_sound h hl (by omega)

theorem Covers.join {f : ℕ → Bool} {lo hi : ℕ} (m : ℕ)
    (a : Covers f lo m) (b : Covers f m hi) : Covers f lo hi := by
  intro j hj hk
  rcases lt_or_ge j m with h | h
  · exact a j hj h
  exact b j h hk

def RangeTests (f : ℕ → ℕ → Bool) (hi : ℕ) : Prop := ∀ i < 3, Covers (f i) 0 hi

theorem RangeTests.three {f : ℕ → ℕ → Bool} {hi : ℕ}
    (a : Covers (f 0) 0 hi) (b : Covers (f 1) 0 hi) (c : Covers (f 2) 0 hi) : RangeTests f hi := by
  intro i h
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;> assumption

variable {T U : Packed}

theorem resume_eq (h : RangeTests (rowTest T) 2048)
    (r : ℕ) {i j : ℕ} (hi : i < 3) (hj : j < period (12 + r)) :
    resume T r i j = fastApprox (12 + r) i j := by
  induction r generalizing i j with
  | zero =>
    have he : checkpoint T i j = atNat (fastApprox 12 i) j :=
      of_decide_eq_true (h i hi j (Nat.zero_le _) hj)
    rw [atNat_eq] at he
    exact he
  | succ r ih =>
    have hp : 0 < period (12 + r) := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
    have he (d t : ℕ) (hd : d < 3) :
        resume T r d (t % period (12 + r)) = fastApprox (12 + r) d (t % period (12 + r)) :=
      ih hd (Nat.mod_lt _ hp)
    rw [resume, ← Nat.add_assoc, fastApprox]
    simp only [atNat_eq, show ∀ t, resume T r i (t % period (12 + r)) =
      fastApprox (12 + r) i (t % period (12 + r)) from fun t => he i t hi,
      show ∀ t, resume T r (i - 1) (t % period (12 + r)) =
      fastApprox (12 + r) (i - 1) (t % period (12 + r)) from fun t => he _ t (by omega)]

theorem chunk_eq (h : RangeTests (rowTest T) 2048)
    (g : RangeTests (chunkTest T U) 1024) {i b : ℕ} (hi : i < 3) (hb : b < 1024) :
    datum U i b = ∑ l ∈ range 16, (fastApprox 15 i (16 * b + l)).sq := by
  have he : chunk T i b = datum U i b := of_decide_eq_true (g i hi b (Nat.zero_le _) hb)
  rw [← he,chunk,acc_eq]
  refine sum_congr rfl fun l hl => ?_
  rw [atNat_eq]
  refine congrArg Pair.sq (resume_eq h 3 hi ?_)
  change 16 * b + l < 16384
  rw [mem_range] at hl
  omega

private theorem flatten (f : ℕ → ℕ) (n : ℕ) :
    ∑ r ∈ range n, ∑ l ∈ range 16, f (16 * r + l) = ∑ i ∈ range (16 * n), f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]

theorem panel_eq (h : RangeTests (rowTest T) 2048)
    (g : RangeTests (chunkTest T U) 1024) {i : ℕ} (hi : i < 3) (b : ℕ) :
    panel U i b = fastMass i b := by
  rw [panel,fastMass,acc_eq,acc_eq,show 432 = 16 * 27 by decide,← flatten]
  refine sum_congr rfl fun r _ => ?_
  rw [chunk_eq h g hi (Nat.mod_lt _ (by decide))]
  refine sum_congr rfl fun l hl => ?_
  rw [atNat_eq,show period 15 = 16384 by decide]
  rw [mem_range] at hl
  rw [show (32 * b + (16 * r + l)) % 16384 = 16 * ((2 * b + r) % 1024) + l by omega]

theorem tests_of_tables (h : RangeTests (rowTest T) 2048)
    (g : RangeTests (chunkTest T U) 1024) (p : RangeTests (panelTest U) 512) : OrbitTests := by
  intro i hi b hb
  have he := p i hi b (Nat.zero_le _) hb
  rw [panelTest,panel_eq h g hi] at he
  rw [← validMass_eq]
  exact he

end CollatzLocal.Narrow.Orbit
end
