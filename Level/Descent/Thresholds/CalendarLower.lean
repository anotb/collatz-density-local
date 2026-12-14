module

public import Level.Descent.Thresholds.Window

/-!
# A lower bound on the excess at the last minimum

Use the first new minimum at or after one full block. Between the end
of the block and that minimum the excess cannot fall below the worst
prefix excess of the block. At the new minimum every additional unit
of deficit also reduces the possible rank.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record.Calendar

open Finset CollatzLocal.Rival CollatzLocal.Slide

variable {x t i n d h a b v : ℕ}

/-- If the running minimum from n onwards is first attained after n,
the preceding minimum is strictly before n. -/
theorem later_minimum (ht : Low 27 43 x t) (hn : n ≤ t)
    (hc : ∀ j ≤ n, j ≤ 2 * oddCount x j + h) :
    ∃ d, n ≤ d ∧ d ≤ t ∧ Low 27 43 x d ∧ d ≤ 2 * oddCount x d + h := by
  classical
  have he : ∃ k, n ≤ k ∧ Low 27 43 x k := ⟨t,hn,ht⟩
  let k := Nat.find he
  obtain ⟨hk, hl⟩ := Nat.find_spec he
  change n ≤ k at hk
  refine ⟨k, hk, Nat.find_min' he ⟨hn,ht⟩, hl, ?_⟩
  rcases hk.eq_or_lt with heq | hlt
  · exact hc k heq.ge
  obtain ⟨j, hj, hjl, hval⟩ := choose_prefix x (k-1)
  have hjn : j < n := lt_of_not_ge fun hj' =>
    (Nat.find_min he (by change j < k; omega)) ⟨hj',hjl⟩
  have hm : oddCount x (k-1) ≤ oddCount x k := by
    have hu := joint x (k-1) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu
    omega
  have hd := hc j hjn.le
  omega

/-- A rank overrun of e costs at most e additional units. -/
def Lower (b v : ℕ) : Prop :=
  ∀ {x t : ℕ}, (∀ j, 128 ≤ advance x j) → Low 27 43 x t → Controlled x t →
    ∀ i ≤ t, Low 27 43 x i → ∀ e, Nat.log 2 (advance x i) ≤ b + e →
      t + 2 * oddCount x i ≤ i + 2 * oddCount x t + v + e +
        (622 - Nat.log 2 (advance x t))

theorem lower_begin : Lower 620 0 := by
  intro x t large ht _ i hi _ e he
  have hb : 2 ^ (Nat.log 2 (advance x t) - 1) + 47 ≤ advance (advance x i) (t-i) := by
    rw [← Slide.add, Nat.add_sub_of_le hi]
    exact room_rank (large t)
  have hc := clock_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (advance x i))
    hb (ht.suffix hi) (by decide) (by decide)
  have hj := joint x i (t-i)
  rw [Nat.add_sub_of_le hi] at hj
  omega

theorem lower_step (hv : Lower a v) (sq : 92 * b ≤ h ^ 2) (hh : 46 ≤ h)
    (room : 317 * b + 800 < 400 * (a + 1) + 317 * h) : Lower b (v + h) := by
  intro x t large ht hc i hi hl e he
  let n := Nat.log 2 (advance x i)
  have hn : n ≤ b + e := he
  have hs : 92 * n ≤ (h + e) ^ 2 := by
    nlinarith only [hn, sq, Nat.mul_le_mul_right e hh, Nat.zero_le (e^2)]
  have hu := hc i hi hl
  rcases le_total (t-i) n with hd | hd
  · have hm := (hu _ hd (h+e) hs).2
    have hj := joint x i (t-i)
    rw [Nat.add_sub_of_le hi] at hj
    omega
  obtain ⟨d,hdn,hdt,hld,hdc⟩ := later_minimum (ht.suffix hi) hd
    (fun j hj => (hu j hj (h+e) hs).2)
  have hrun : i+d ≤ t := by omega
  have hb : 2 ^ (Nat.log 2 (advance x (i+d)) - 1) + 47 ≤ advance (advance x i) d := by
    rw [← Slide.add]
    exact room_rank (large _)
  have hcast := clock_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (advance x i))
    hb hld (by decide) (by decide)
  let w := e + h + 2 * oddCount (advance x i) d - d
  have hw : w + d = e + h + 2 * oddCount (advance x i) d := by unfold w; omega
  have hnxt : Nat.log 2 (advance x (i+d)) ≤ a + w := by
    change 200 * (_ + d) ≤ 317 * _ + 200 * (n + 1) at hcast
    omega
  have htail := hv large ht hc (i+d) hrun (extend hl hld) w hnxt
  rw [joint] at htail
  omega

end CollatzLocal.Descent.Record.Calendar
end
