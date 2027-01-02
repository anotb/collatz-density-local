module
public import FanVectorPair

/-! Exact equality between consecutive proposed packed states. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Vector
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 150000

abbrev State := Bool → ℕ → ℕ
def agree (x y : State) : Prop := ∀ s r, r<243 → x s r = y s r

def stepper (alt : Bool) (t : ℕ) (v : State) (up : Bool) (r : ℕ) :=
  mixedWith (readRow v up) (readRow v (turn alt up)) t r (share r)

def advanceBy (alt : Bool) (d : ℕ) (v : State) : ℕ → State
  | 0 => v
  | n+1 => stepper alt (d+n) (advanceBy alt d v n)

def compareRows (f g : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (memo f n == memo g n) && compareRows f g n

def matchesState (v w : State) :=
  compareRows (v false) (w false) 243 && compareRows (v true) (w true) 243

theorem compareRows_spec {f g : ℕ → ℕ} {n : ℕ} (h : compareRows f g n)
    (r : ℕ) (hr : r<n) : f r = g r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [compareRows,Bool.and_eq_true, memo_eq, memo_eq, beq_iff_eq] at h
    by_cases he : r=n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem matchesState_agree {v w : State} (h : matchesState v w) : agree v w := by
  rw [matchesState,Bool.and_eq_true] at h
  intro s r hr
  cases s
  · exact compareRows_spec h.1 r hr
  · exact compareRows_spec h.2 r hr

theorem stepper_agree {v w : State} (h : agree v w) (alt : Bool) (t : ℕ) :
    agree (stepper alt t v) (stepper alt t w) := by
  intro up r _
  have hp (s : Bool) (z : ℕ) (hz : z<81) : project (v s) t z = project (w s) t z := by
    have hg (q : ℕ) : grab (v s) t z q = grab (w s) t z q := by
      dsimp only [grab]
      rw [h _ (z+81*((stride t*q)%3)) (by omega)]
    rw [project,project,hg,hg,hg]
  dsimp only [stepper,mixedWith]
  simp only [readRow_eq]
  rw [h up (2*r%243) (Nat.mod_lt _ (by decide)),hp _ ((2*r-1)/3%81) (by omega)]

theorem advanceBy_agree {a b alt : Bool} {v : State} {d : ℕ}
    (h : agree (machine a b alt d) v) (n : ℕ) :
    agree (machine a b alt (d+n)) (advanceBy alt d v n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro s r hr
    rw [← Nat.add_assoc, machine, advanceBy]
    exact stepper_agree ih alt (d+n) s r hr

theorem from_cut {a b alt : Bool} {d : ℕ} {v w : State}
    (h : agree (machine a b alt d) v) (n : ℕ) (hc : matchesState (advanceBy alt d v n) w) :
    agree (machine a b alt (d+n)) w :=
  fun s r hr => (advanceBy_agree h n s r hr).trans (matchesState_agree hc s r hr)

theorem all_agree {v w : State} (h : agree v w) (u : ℕ) (s : Bool) (n : ℕ) (hn : n≤243) :
    all u (v s) n = all u (w s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [all,all,ih (by omega),memo_eq,memo_eq,h _ n (by omega)]

theorem finish {a b alt up : Bool} {w : State}
    (h : agree (machine a b alt 92) w) (hc : all (ceiling a b alt up) (w up) 243) :
    report a b alt up := by
  rw [report,all_agree h _ _ 243 le_rfl]
  exact hc

theorem initial (a b alt : Bool) : agree (machine a b alt 0) (loaded a b) := by
  intro s r _
  rw [machine]

#print axioms finish
#print axioms from_cut
end CollatzLocal.TritCube.Path.Fan.Vector
end
