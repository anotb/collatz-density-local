module
public import FanTidePackLogical
public import FanTidePackChain

/-! A high digit is introduced only when a mark is taken. Between two
branching residues the input only doubles. Four past vectors suffice
because every unit becomes a branching residue within three doublings. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
open Raw
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1500000

def waitAt (r : ℕ) :=
  if r%9=2 ∨ r%9=8 then 0 else if r%9=1 ∨ r%9=4 then 1 else if r%9=5 then 2 else 3

theorem wait_bound (r : ℕ) : waitAt r < 4 := by
  unfold waitAt
  split_ifs <;> decide

theorem wait_step {d r : ℕ} (hd : Supported d) (hr : r%3≠0) (hg : Raw.legal r=false) :
    waitAt r = waitAt (2*r%rows d)+1 := by
  have h : (2*r%rows d)%9=2*r%9 :=
    Nat.mod_mod_of_dvd _ (by rcases hd with rfl|rfl <;> decide)
  simp only [Raw.legal,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at hg
  unfold waitAt
  rw [h, ← Nat.mul_mod_mod 2 r 9]
  rcases (show r%9=1 ∨ r%9=4 ∨ r%9=5 ∨ r%9=7 by omega) with hl|hl|hl|hl <;>
    rw [hl] <;> decide

theorem nonzero {d : ℕ} (hd : Supported d) (r : ℕ) : 2*r%rows d<rows d :=
  Nat.mod_lt _ (by rcases hd with rfl|rfl <;> decide)

theorem unit_double {d r : ℕ} (hd : Supported d) (hr : r%3≠0) : (2*r%rows d)%3≠0 := by
  rw [Nat.mod_mod_of_dvd _ (by rcases hd with rfl|rfl <;> decide : 3∣rows d)]
  omega

theorem memo_eq (v : State) : memo v = v := by
  funext r
  cases r <;> rfl

def Hits (d u : ℕ) (up : Bool) (t : ℕ) (v : State) : Prop :=
  0<t → ∀ r, r<rows d → Raw.legal r=true → v (addr r) = frame d u up t r

def Close (d u : ℕ) (up : Bool) (t : ℕ) (v : State) (k : ℕ) : Prop :=
  ∀ r, r<rows d → r%3≠0 → waitAt r<k → v r = frame d u up t r

def fill (d u : ℕ) (up : Bool) (t : ℕ) (a z : State) : State :=
  if t=0 then loaded d u up.toNat else patch d (t-1) z a

variable {d u t : ℕ} {up : Bool} {a b c e v : State}

theorem stayed (hd : Supported d) (ht : t≤71) {k : ℕ}
    (ok : Correct u up) (ha : Hits d u up t a) (hz : Close d u up (t-1) v k) :
    Close d u up t (fill d u up t a v) (k+1) := by
  intro r hr hs hw
  cases t with
  | zero => exact frame0 hd ok r
  | succ t =>
    rw [fill,ite_eq_right (by omega : t+1≠0),Nat.add_sub_cancel,patch]
    by_cases hl : Raw.legal r = true
    · rw [ite_eq_left hl]
      exact ha (Nat.succ_pos _) r hr hl
    · have hg : Raw.legal r=false := Bool.eq_false_iff.mpr hl
      have hq : waitAt (2*r%rows d)<k := by rw [wait_step hd hs hg] at hw;omega
      have hm : ¬ (r%9 = 2 ∨ r%9 = 8) := by simpa [Raw.legal] using hl
      rw [ite_eq_right hl,memo_eq,←advance_frame hd t r (by omega),mixed]
      simp only [hm,↓reduceIte,unmarked]
      rw [hz _ (nonzero hd _) (unit_double hd hs) hq,Nat.add_sub_cancel]

theorem current (hd : Supported d) (ht : t≤71) (ok : Correct u up)
    (ha : Hits d u up t a) (hb : Hits d u up (t-1) b)
    (hc : Hits d u up (t-2) c) (he : Hits d u up (t-3) e) :
    Close d u up t (view d u up.toNat t a b c e) 4 := by
  have z : Close d u up (t-3-1) nil 0 := fun _ _ _ h => by omega
  have h1 := stayed hd (by omega : t-3≤71) ok he z
  have h2 := stayed hd (by omega : t-2≤71) ok hc h1
  have h3 := stayed hd (by omega : t-1≤71) ok hb h2
  have h4 := stayed hd ht ok ha h3
  rw [view]
  unfold fill at h4
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ 4≤t by omega) with h|h|h|h|h
  · subst t; exact h4
  · subst t; exact h4
  · subst t; exact h4
  · subst t; exact h4
  · simpa only [Nat.sub_sub,show (1:ℕ)+1=2 from rfl,show (2:ℕ)+1=3 from rfl,
      show (3:ℕ)+1=4 from rfl,ite_eq_right (by omega : t≠0),
      ite_eq_right (by omega : t≠1),ite_eq_right (by omega : t≠2),
      ite_eq_right (by omega : t≠3),ite_eq_right (by omega : t-1≠0),
      ite_eq_right (by omega : t-2≠0),ite_eq_right (by omega : t-3≠0)] using h4

theorem mix_at (hd : Supported d) (ht : t≤71) (hv : Close d u up t v 4)
    {r : ℕ} (hr : r%3≠0) :
    mixed d (memo v) t r (Raw.share r) = frame d u up (t+1) r := by
  rw [←advance_frame hd t r ht,mixed,mixed,memo_eq]
  have hi : unmarked d v t r=unmarked d (frame d u up t) t r := by
    rw [unmarked,unmarked,hv _ (nonzero hd _) (unit_double hd hr) (wait_bound _)]
  rw [hi]
  by_cases h : r%9=2 ∨ r%9=8
  · let z := (2*r-1)/3%(rows d/3)
    have hu (q : ℕ) :
        grab d v t z q=grab d (frame d u up t) t z q := by
      let x := z+rows d/3*(stride t*q%3)
      have hx : x<rows d := by
        rcases hd with h|h
        · subst d; change (2*r-1)/3%81+81*(stride t*q%3)<243; omega
        · subst d; change (2*r-1)/3%2187+2187*(stride t*q%3)<6561; omega
      have hs : x%3≠0 := by
        rcases hd with h'|h'
        · subst d; change ((2*r-1)/3%81+81*(stride t*q%3))%3≠0; omega
        · subst d; change ((2*r-1)/3%2187+2187*(stride t*q%3))%3≠0; omega
      dsimp only [grab]
      rw [hv _ hx hs (wait_bound _)]
    have hp : project d v t z=project d (frame d u up t) t z := by
      rw [project,project,hu,hu,hu]
    dsimp only [z] at hp
    simp only [hp]
  · simp only [h,↓reduceIte]

#print axioms current
#print axioms mix_at
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
end
