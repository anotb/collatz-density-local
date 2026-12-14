module

public import Level.Count.Lift.LiftReplay

/-!
# A budget certificate with an arbitrary starting row

The first available bound can be at any odd count of the form 36 + 13k.
A certificate contains only integer row records, successful Boolean checks
and a final entry. The two local expansion laws are independent inputs.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

variable {s : Chart} {G F : Finset ℕ} {q k k₀ K near far lower row w e B D : ℕ}

/-- The only start requirement is that its cost fits at the first used row. -/
structure Start (s : Chart) (G F : Finset ℕ) (k₀ : ℕ) : Prop where
  header : Deficit G 600 (odds k₀) (clock s.base k₀) s.seed
  loss : LiftLoss G F 600 1800 512
  coarse : Laws s G 600
  fine : Laws s F 2400

private def reset (s : Chart) : Chart := {s with seed := 0}

private theorem Start.reset (h : Start s G F k₀) : Inputs (LiftReplay.reset s) G F :=
  ⟨Deficit.zero _ _ _ _, h.loss, ⟨h.coarse.failure, h.coarse.success⟩,
    ⟨h.fine.failure, h.fine.success⟩⟩

/-- Only the header branch of the verifier depends on the seed deficit. -/
theorem Start.entry (h : Start s G F k₀) (hk : k₀ ≤ k) (hq : q = 600 ∨ q = 2400)
    (hn : Reached s G F q (k - 1) near) (hf : Reached s G F q (k - 2) far)
    (hl : Reached s G F 600 k lower) (ht : checkEntry s q k near far lower e w = true) :
    Entry (targets G F q) q s.base k e := by
  by_cases hv : w % 8 < 5
  · have hr : checkEntry (LiftReplay.reset s) q k near far lower e w = true := by
      unfold checkEntry at ht ⊢
      split_ifs at ht ⊢ <;> first | exact ht | omega
    exact checked_entry (s := LiftReplay.reset s) h.reset hq hn hf hl hr
  simp only [checkEntry, ite_eq_right (by omega : ¬w % 8 < 2),
    ite_eq_right (by omega : ¬w % 8 < 4), ite_eq_right (by omega : ¬w % 8 = 4),
    decide_eq_true_eq] at ht
  obtain ⟨rfl, _, hd⟩ := ht
  unfold Entry
  exact h.header.inherit (by decide) (by unfold odds; omega) (by unfold odds clock; omega) hd

private theorem covered_index {p : ℕ → Bool} {j n : ℕ}
    (h : allLt p n = true) (hj : j < n) : p j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLt, Bool.and_eq_true] at h
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hlt
    · exact h.1
    exact ih h.2 hlt

theorem Start.line (h : Start s G F k₀) (hk : k₀ ≤ k) (hq : q = 600 ∨ q = 2400)
    (hn : Reached s G F q (k - 1) near) (hf : Reached s G F q (k - 2) far)
    (hl : Reached s G F 600 k lower) (ht : checkLine s q k near far lower row w = true) :
    Reached s G F q k row := by
  intro j hj
  unfold checkLine at ht
  have hp := covered_index ht (show j / 64 < size row / 64 + 1 by omega)
  have hc := covered_index hp (show j % 64 < 64 by omega)
  have htest : (decide (size row ≤ j) ||
      checkEntry s q k near far lower (cell row j) (bits w (80 * j) 80)) = true := by
    simpa only [Nat.div_add_mod] using hc
  rcases Bool.or_eq_true_iff.mp htest with hbad | hpass
  · exact (not_le.mpr hj (of_decide_eq_true hbad)).elim
  exact h.entry hk hq hn hf hl hpass

/-- A sparse row may be absent. A present row has a successful check against
the two preceding rows, and on the fine side against the current coarse row. -/
def Certified (s : Chart) (k₀ K : ℕ) (rows : ℕ → ℕ → ℕ) : Prop :=
  ∀ k ≤ K, ∀ q, (q = 600 ∨ q = 2400) →
    size (rows q k) = 0 ∨
      (0 < k ∧ k₀ ≤ k ∧ ∃ w,
        checkLine s q k (rows q (k-1)) (rows q (k-2))
          (if q = 2400 then rows 600 k else 0) (rows q k) w = true)

/-- The endpoint is certified entirely by integer data. -/
def Audited (s : Chart) (k₀ K B D : ℕ) : Prop :=
  ∃ rows : ℕ → ℕ → ℕ, Certified s k₀ K rows ∧ ∃ j,
    pos (cell (rows 2400 K) j) ≤ B ∧ D ≤ value (cell (rows 2400 K) j)

variable {rows : ℕ → ℕ → ℕ}

theorem Certified.reached (cert : Certified s k₀ K rows) (h : Start s G F k₀) (hk : k ≤ K) :
    Reached s G F 600 k (rows 600 k) ∧ Reached s G F 2400 k (rows 2400 k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hc : Reached s G F 600 k (rows 600 k) := by
      rcases cert k hk 600 (.inl rfl) with he | ⟨hp, ht, w, hw⟩
      · exact fun j hj => (by omega)
      exact h.line ht (.inl rfl) (ih (k-1) (by omega) (by omega)).1
        (ih (k-2) (by omega) (by omega)).1 (Line.empty _ _ _ _) hw
    refine ⟨hc, ?_⟩
    rcases cert k hk 2400 (.inr rfl) with he | ⟨hp, ht, w, hw⟩
    · exact fun j hj => (by omega)
    exact h.line ht (.inr rfl) (ih (k-1) (by omega) (by omega)).2
      (ih (k-2) (by omega) (by omega)).2 hc hw

theorem Audited.endpoint {C x : ℕ} (audit : Audited s k₀ K B D)
    (h0 : Deficit G 600 (36 + 13 * k₀) C x) (hc : C ≤ s.base + 187 * k₀)
    (hx : s.seed ≤ x) (loss : LiftLoss G F 600 1800 512)
    (coarse : Laws s G 600) (fine : Laws s F 2400) :
    Deficit F 2400 (36 + 13 * K) (s.base + 187 * K + 107 * B) D := by
  obtain ⟨rows, cert, j, hb, hd⟩ := audit
  have hp : Start s G F k₀ := ⟨h0.mono (by decide) hc hx, loss, coarse, fine⟩
  exact finished (cert.reached hp (le_refl K)).2 hb hd

end CollatzLocal.Narrow.LiftReplay
end
