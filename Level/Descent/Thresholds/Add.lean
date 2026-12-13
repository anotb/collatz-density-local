module

public import Level.Descent.Thresholds.Calm
public import Level.Descent.Thresholds.Prefix

/-! Adding deviations across successive minima of the tilted count. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

def CloseDate (x i j h : ℕ) : Prop :=
  2 * oddCount x j + i ≤ 2 * oddCount x i + j + h ∧
  2 * oddCount x i + j ≤ 2 * oddCount x j + i + h

def Controlled (x t : ℕ) : Prop :=
  ∀ i ≤ t, Low 27 43 x i → Calm (advance x i)

def Budget (b v : ℕ) : Prop :=
  ∀ {x t : ℕ}, (∀ i, 128 ≤ advance x i) → Low 27 43 x t → Controlled x t →
    ∀ i ≤ t, Low 27 43 x i → Nat.log 2 (advance x i) ≤ b →
    ∃ j, i ≤ j ∧ j ≤ t ∧ Low 27 43 x j ∧
      (j = t ∨ Nat.log 2 (advance x j) ≤ 2928) ∧ CloseDate x i j v

variable {x i j t d a b h v : ℕ}

theorem close_add (hi : CloseDate x i j h) (hj : CloseDate x j t v) :
    CloseDate x i t (v + h) := by unfold CloseDate at *; omega

theorem close_local (hu : Calm (advance x i)) (hd : d ≤ Nat.log 2 (advance x i))
    (hb : 92 * Nat.log 2 (advance x i) ≤ h ^ 2) : CloseDate x i (i + d) h := by
  unfold CloseDate
  rw [joint]
  have := hu d hd h hb
  omega

theorem begin_budget : Budget 2928 0 := by
  intro x t _ _ _ i hi hl hn
  exact ⟨i,le_rfl,hi,hl,.inr hn,by unfold CloseDate; omega⟩

theorem enlarge (hv : Budget a v) (sq : 92 * b ≤ h ^ 2)
    (room : 159600 * b + 158500 * h + 400000 ≤ 200000 * a) :
    Budget b (v + h) := by
  intro x t large ht hc i hi hl hb
  let n := Nat.log 2 (advance x i)
  have hn : n ≤ b := hb
  have hq := (Nat.mul_le_mul_left 92 hn).trans sq
  have hu := hc i hi hl
  rcases le_total (t-i) n with he|he
  · have hw := close_local hu he hq
    rw [Nat.add_sub_of_le hi] at hw
    exact ⟨t,hi,le_rfl,ht,.inl rfl,by unfold CloseDate at *; omega⟩
  obtain ⟨d,hd,hld,hcost⟩ := choose_prefix (advance x i) n
  have high : 128 ≤ advance (advance x i) d := by
    rw [← Slide.add]
    exact large _
  have next : Nat.log 2 (advance x (i + d)) ≤ a := by
    have hx : advance x i < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Slide.add]
    exact next_rank hx high hld hcost (hu n le_rfl h hq).1 (by omega)
  obtain ⟨j,hj,hjt,hj',hr,hc'⟩ :=
    hv large ht hc (i + d) (by omega) (extend hl hld) next
  exact ⟨j,by omega,hjt,hj',hr,close_add (close_local hu hd hq) hc'⟩

end CollatzLocal.Descent.Record
end
