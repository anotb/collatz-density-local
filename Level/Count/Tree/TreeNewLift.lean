module

public import Level.Count.Tree.TreeNewGrowth
public import Level.Count.Tree.TreeNewBits

/-!
# Recovering the top trit by a finite monotone recurrence

The low table u is a lower bound for the projected entries. A round
passes through the next branching point on the principal arm. The class
with no side arm takes an extra step. If round four dominates round zero,
then the maximum of the first four rounds is bounded by its own update.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NewPack

def shrink (x : ℕ) : ℕ := main * x / 268435456

def advance (x y : ℕ) : ℕ :=
  min (134217727 * 268435456) (min (main * x + y) (220 * (main * x))) / 268435456

def step (u : ℕ → ℕ) (v : Bool → ℕ → ℕ) (side : Bool) (h : ℕ) : ℕ :=
  if side then advance (shrink (v false (16 * h + 14))) (short * u (2 * h + 1))
  else advance (v true (4 * h)) (extra * u (4 * h))

def layer (u : ℕ → ℕ) : ℕ → Bool → ℕ → ℕ
  | 0, side, h => u (3 * h + if side then 2 else 0)
  | t+1, side, h => step u (layer u t) side h

def peak (u : ℕ → ℕ) : ℕ → Bool → ℕ → ℕ
  | 0, side, h => layer u 0 side h
  | t+1, side, h => max (peak u t side h) (layer u (t+1) side h)

def good (u : ℕ → ℕ) (h : ℕ) : Prop :=
  u (3 * h + 0) ≤ layer u 4 false h ∧
  u (3 * h + 2) ≤ layer u 4 true h ∧
  268435456 * u (3 * h + 1) ≤ main * u (12 * h + 6)

structure Table (u : ℕ → ℕ) : Prop where
  bound : ∀ i, u i ≤ 134217727
  tip : 134217727 ≤ 61 * u 1
  rows : ∀ h, good u h

variable {u : ℕ → ℕ} {x y z i j t : ℕ} {side : Bool}

theorem shrink_bound (hx : x ≤ 134217727) : shrink x ≤ 134217727 := by
  unfold shrink main
  omega

theorem advance_bound (x y : ℕ) : advance x y ≤ 134217727 := by
  unfold advance
  omega

theorem layer_bound (hu : ∀ i, u i ≤ 134217727) (t : ℕ) (s : Bool) (h : ℕ) :
    layer u t s h ≤ 134217727 := by
  cases t with
  | zero => exact hu _
  | succ t =>
    rw [layer,step]
    split <;> exact advance_bound _ _

theorem peak_le (h : ∀ k ≤ t, layer u k side i ≤ z) : peak u t side i ≤ z := by
  induction t with
  | zero => exact h _ le_rfl
  | succ t ih =>
    rw [peak]
    exact max_le (ih fun k hk => h k (by omega)) (h _ le_rfl)

theorem layer_le (hj : j ≤ t) (u : ℕ → ℕ) (s : Bool) (i : ℕ) :
    layer u j s i ≤ peak u t s i := by
  induction t with
  | zero => rw [show j = 0 by omega,peak]
  | succ t ih =>
    rw [peak]
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · exact (ih (by omega)).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem step_mono {a b : Bool → ℕ → ℕ} (h : ∀ s i, a s i ≤ b s i)
    (u : ℕ → ℕ) (side : Bool) (i : ℕ) : step u a side i ≤ step u b side i := by
  cases side
  · have := h true (4*i)
    simp only [step, Bool.false_eq_true, ite_false, advance, main]
    omega
  · have := h false (16*i+14)
    simp only [step, ite_true, advance, shrink, main]
    omega

theorem Table.stable (c : Table u) (side : Bool) (i : ℕ) :
    peak u 3 side i ≤ step u (peak u 3) side i := by
  have up (k : ℕ) (hk : k ≤ 3) : layer u (k+1) side i ≤ step u (peak u 3) side i := by
    rw [layer]
    exact step_mono (layer_le hk u) u side i
  apply peak_le
  rintro (_ | k) hk
  · refine le_trans ?_ (up 3 le_rfl)
    cases side
    · exact (c.rows i).1
    · exact (c.rows i).2.1
  · exact up k (by omega)

def lifted (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 3 = 0 then peak u 3 false (i / 3)
  else if i % 3 = 1 then shrink (peak u 3 false (4 * (i / 3) + 2))
  else peak u 3 true (i / 3)

theorem lifted_zero (u : ℕ → ℕ) (h : ℕ) :
    lifted u (3 * h) = peak u 3 false h := by
  rw [lifted, ite_eq_left (by omega), show 3 * h / 3 = h by omega]

theorem lifted_one (u : ℕ → ℕ) (h : ℕ) :
    lifted u (3 * h + 1) = shrink (peak u 3 false (4 * h + 2)) := by
  rw [lifted, ite_eq_right (by omega), ite_eq_left (by omega), show (3 * h + 1) / 3 = h by omega]

theorem lifted_two (u : ℕ → ℕ) (h : ℕ) :
    lifted u (3 * h + 2) = peak u 3 true h := by
  rw [lifted, ite_eq_right (by omega), ite_eq_right (by omega), show (3 * h + 2) / 3 = h by omega]

theorem Table.below (c : Table u) (i : ℕ) : u i ≤ lifted u i := by
  let h := i / 3
  rcases (show i = 3*h ∨ i = 3*h+1 ∨ i = 3*h+2 by unfold h; omega) with he | he | he
  · rw [he,lifted_zero]
    exact layer_le (by decide : 0 ≤ 3) u false h
  · rw [he,lifted_one]
    have hs := (c.rows h).2.2
    have hp : u (12*h+6) ≤ peak u 3 false (4*h+2) := by
      rw [show 12*h+6 = 3*(4*h+2) by omega]
      exact layer_le (by decide : 0 ≤ 3) u false (4 * h + 2)
    unfold shrink
    unfold main at *
    omega
  · rw [he,lifted_two]
    exact layer_le (by decide : 0 ≤ 3) u true h

theorem Table.top (c : Table u) (i : ℕ) : lifted u i ≤ 134217727 := by
  have hp (s : Bool) (j : ℕ) : peak u 3 s j ≤ 134217727 :=
    peak_le fun k _ => layer_bound c.bound k s j
  rw [lifted]
  split
  · exact hp _ _
  split
  · exact shrink_bound (hp _ _)
  exact hp _ _

private theorem advance_le (h : z ≤ advance x y) :
    268435456 * z ≤ 76917044 * x + y ∧
    268435456 * z ≤ 220 * (76917044 * x) := by
  unfold advance main at h
  omega

theorem Table.expand (c : Table u) (h : ℕ) : NewTree.armRow (lifted u) h := by
  have h₀ := c.stable false h
  have h₂ := c.stable true h
  simp only [step,Bool.false_eq_true,ite_false,ite_true] at h₀ h₂
  obtain ⟨l₀,k₀⟩ := advance_le h₀
  obtain ⟨l₂,k₂⟩ := advance_le h₂
  have hm := c.below (4*h)
  have hn := c.below (2*h+1)
  rw [NewTree.armRow, Nat.add_zero, Nat.add_zero, lifted_zero, lifted_one, lifted_two,
    show 12*h+2 = 3*(4*h)+2 by omega, lifted_two,
    show 12*h+6 = 3*(4*h+2) by omega, lifted_zero,
    show 12*h+10 = 3*(4*h+3)+1 by omega, lifted_one,
    show 4*(4*h+3)+2 = 16*h+14 by omega]
  refine ⟨?_,k₀,?_,?_,k₂⟩
  · exact l₀.trans (Nat.add_le_add_left (Nat.mul_le_mul_left extra hm) _)
  · unfold shrink main
    omega
  · exact l₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_left short hn) _)

theorem Table.principal (c : Table u) : NewTree.PrincipalTable := by
  have ht := c.tip.trans (Nat.mul_le_mul_left 61 (c.below 1))
  exact ⟨lifted u, by omega, fun i => (c.top i).trans ht, c.expand⟩

end CollatzLocal.Narrow.NewPack
end
