module
public import FanTideMomentCold
public import FanVectorChunk

/-! Cut at date ten to bound the memory used in kernel replay. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Cold
open CollatzLocal.TritCube.Path.Fan.Vector
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

def follow (v : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, r => v r
  | t+1, r =>
    let w := memo (follow v t)
    mixedWith w (fun i => collapse (10+t) (w i)) (10+t) r (Tide.Pack.share (r%243))

def front (k : ℕ) (up : Bool) (v : ℕ → ℕ) :=
  compareRows (machine k up 10) v 243 && checks k up 10

def tail (k : ℕ) (up : Bool) (v : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => test (coldCap k up (10+t)) (follow v t 146) && tail k up v t

theorem follow_eq {k : ℕ} {up : Bool} {v : ℕ → ℕ} (h : front k up v)
    (t r : ℕ) (hr : r<243) : machine k up (10+t) r = follow v t r := by
  induction t generalizing r with
  | zero =>
    rw [front,Bool.and_eq_true] at h
    exact compareRows_spec h.1 r hr
  | succ t ih =>
    let w := machine k up (10+t)
    let g := follow v t
    let p := fun i => collapse (10+t) (w i)
    let q := fun i => collapse (10+t) (g i)
    let z := (2*r-1)/3%81
    have hz : z<81 := Nat.mod_lt _ (by decide)
    have hp : project p (10+t) z = project q (10+t) z := by
      have hg (j : ℕ) : grab p (10+t) z j = grab q (10+t) z j := by
        dsimp only [grab,p,q,w,g]
        rw [ih (z+81*(stride (10+t)*j%3)) (by omega)]
      rw [project,project,hg,hg,hg]
    rw [←Nat.add_assoc,machine,follow]
    simp only [memo_eq]
    change mixedWith w p (10+t) r _ = mixedWith g q (10+t) r _
    dsimp only [mixedWith,w,g]
    rw [ih (2*r%243) (by omega),hp]

theorem combine {k : ℕ} {up : Bool} {v : ℕ → ℕ} (h : front k up v) {n : ℕ}
    (ht : tail k up v n) : checks k up (10+n) := by
  induction n with
  | zero =>
    rw [front,Bool.and_eq_true] at h
    exact h.2
  | succ n ih =>
    rw [tail,Bool.and_eq_true] at ht
    rw [←Nat.add_assoc,checks,Bool.and_eq_true,follow_eq h n 146 (by decide)]
    exact ⟨ht.1, ih ht.2⟩

#print axioms combine
end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Cold
end
