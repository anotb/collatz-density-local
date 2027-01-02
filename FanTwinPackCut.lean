module
public import FanTwinPackLogical
public import FanTidePackCut

/-! Four legal planes for each sign suffice. Every unit reaches
a legal row within three doublings, preserving the sign. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
open Raw
open Tide.Pack (waitAt wait_bound wait_step nonzero unit_double memo_eq)
open Tide.Pack.Raw (State nil rows patch addr unmarked memo grab project)
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1500000

structure Plan (u : Bool) where
  scan : ℕ → Bool → State
  first : ∀ s r, loaded u s r = scan 0 s r
  advance : ∀ s t r, t≤71 →
    mixed (scan t s) (scan t (!s)) t r (Tide.Pack.Raw.share r) = scan (t+1) s r

def plan (u : Bool) : Plan u := ⟨frame u, frame0 u, advance_frame u⟩

variable {u : Bool}

def Hits (P : Plan u) (up : Bool) (t : ℕ) (v : State) : Prop :=
  0<t → ∀ r, r<rows 16 → Tide.Pack.Raw.legal r=true → v (addr r) = P.scan t up r

def Close (P : Plan u) (up : Bool) (t : ℕ) (v : State) (k : ℕ) : Prop :=
  ∀ r, r<rows 16 → r%3≠0 → waitAt r<k → v r = P.scan t up r

def fill (u : Bool) (up : Bool) (t : ℕ) (a z : State) : State :=
  if t=0 then loaded u up else patch 16 (t-1) z a

variable {P : Plan u} {t : ℕ} {up : Bool} {a b c e v : State}

theorem stayed (ht : t≤71) {k : ℕ}
    (ha : Hits P up t a) (hz : Close P up (t-1) v k) :
    Close P up t (fill u up t a v) (k+1) := by
  intro r hr hs hw
  have hd : Tide.Pack.Supported 16 := .inr rfl
  cases t with
  | zero => exact P.first up r
  | succ t =>
    rw [fill,ite_eq_right (by omega : t+1≠0),Nat.add_sub_cancel,patch]
    by_cases hl : Tide.Pack.Raw.legal r = true
    · rw [ite_eq_left hl]
      exact ha (Nat.succ_pos _) r hr hl
    · have hg : Tide.Pack.Raw.legal r=false := Bool.eq_false_iff.mpr hl
      have hq : waitAt (2*r%rows 16)<k := by rw [wait_step hd hs hg] at hw;omega
      have hm : ¬ (r%9 = 2 ∨ r%9 = 8) := by simpa [Tide.Pack.Raw.legal] using hl
      rw [ite_eq_right hl,memo_eq,←P.advance up t r (by omega),mixed]
      simp only [hm,↓reduceIte,unmarked]
      rw [hz _ (nonzero hd _) (unit_double hd hs) hq,Nat.add_sub_cancel]

private theorem arrange {α : Type} (start zero : α) (f : ℕ → α → α → α)
    (t : ℕ) (a b c e : α) :
    let put := fun i m n => if i=0 then start else f (i-1) n m
    (if t=0 then start else
      let w := if t=1 then start else
        let z := if t=2 then start else
          let y := if t=3 then start else f (t-4) zero e
          f (t-3) y c
        f (t-2) z b
      f (t-1) w a) =
    put t a (put (t-1) b (put (t-2) c (put (t-3) e zero))) := by
  dsimp only
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ 4≤t by omega) with rfl|rfl|rfl|rfl|h
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [ite_eq_right (by omega : t≠0),ite_eq_right (by omega : t≠1),
        ite_eq_right (by omega : t≠2),ite_eq_right (by omega : t≠3),
        ite_eq_right (by omega : t-1≠0),ite_eq_right (by omega : t-2≠0),
        ite_eq_right (by omega : t-3≠0),show t-1-1=t-2 by omega,
        show t-2-1=t-3 by omega,show t-3-1=t-4 by omega]

theorem current (ht : t≤71)
    (ha : Hits P up t a) (hb : Hits P up (t-1) b)
    (hc : Hits P up (t-2) c) (he : Hits P up (t-3) e) :
    Close P up t (view u up t a b c e) 4 := by
  have z : Close P up (t-3-1) nil 0 := fun _ _ _ h => by omega
  have h1 := stayed (by omega : t-3≤71) he z
  have h2 := stayed (by omega : t-2≤71) hc h1
  have h3 := stayed (by omega : t-1≤71) hb h2
  have h4 := stayed ht ha h3
  have eq : view u up t a b c e = fill u up t a
      (fill u up (t-1) b (fill u up (t-2) c (fill u up (t-3) e nil))) :=
    arrange (loaded u up) nil (patch 16) t a b c e
  rw [eq]
  exact h4

theorem mix_at (ht : t≤71) (hv : Close P up t v 4) {w : State} (hw : Close P (!up) t w 4)
    {r : ℕ} (hr : r%3≠0) :
    mixed (memo v) (memo w) t r (Tide.Pack.Raw.share r) = P.scan (t+1) up r := by
  have hd : Tide.Pack.Supported 16 := .inr rfl
  rw [←P.advance up t r ht,mixed,mixed,memo_eq,memo_eq]
  have hi : unmarked 16 v t r=unmarked 16 (P.scan t up) t r := by
    rw [unmarked,unmarked,hv _ (nonzero hd _) (unit_double hd hr) (wait_bound _)]
  rw [hi]
  by_cases h : r%9=2 ∨ r%9=8
  · let z := (2*r-1)/3%2187
    have hu (q : ℕ) :
        grab 16 w t z q=grab 16 (P.scan t (!up)) t z q := by
      let x := z+rows 16/3*(Tide.Pack.Raw.stride t*q%3)
      have hx : x<rows 16 := by
        change (2*r-1)/3%2187+2187*(Tide.Pack.Raw.stride t*q%3)<6561
        omega
      have hs : x%3≠0 := by
        change ((2*r-1)/3%2187+2187*(Tide.Pack.Raw.stride t*q%3))%3≠0
        omega
      dsimp only [grab]
      rw [hw _ hx hs (wait_bound _)]
    have hp : project 16 w t z=project 16 (P.scan t (!up)) t z := by
      rw [project,project,hu,hu,hu]
    dsimp only [z] at hp
    simp only [hp]
  · simp only [h,↓reduceIte]

#print axioms current
#print axioms mix_at
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
end
