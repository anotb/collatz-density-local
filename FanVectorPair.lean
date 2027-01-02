module
public import FanVectorSignal

/-! The eleven-trit envelope for the last two letters.  The Boolean
    'alt' selects the alternating sum.  Direction 'up' is an ordinary
    upper bound, its complement bounds the negative of the observable. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Vector
open Batch (repeatOnes vec copies const_fits vec_congr base)
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 150000

def massNum (a b : Bool) (x : ℕ) := maskWeight x a * maskWeight (move x a) b
def massDen (a : Bool) (x : ℕ) := maskWN x * maskWN (move x a)
def start (a b up : Bool) (x : ℕ) :=
  let u := 2147483648 * massNum a b (x%729)
  let d := massDen a (x%729)
  if up then bias + (u+d-1)/d else bias-u/d

def turn (alt up : Bool) := if alt then !up else up
def logical (a b alt : Bool) : ℕ → Bool → ℕ → ℕ
  | 0, up, x => start a b up x
  | t+1, up, x => scalar (logical a b alt t up) (logical a b alt t (turn alt up)) (share x) x

def strip (a b up : Bool) (r q : ℕ) :=
  start a b up (r+243*q) * repeatOnes 243

def loaded (a b up : Bool) (r : ℕ) :=
  braid (strip a b up r 0) (strip a b up r 1) (strip a b up r 2)

def readRow (v : Bool → ℕ → ℕ) (up : Bool) :=
  if up then memo (v true) else memo (v false)

def machine (a b alt : Bool) : ℕ → Bool → ℕ → ℕ
  | 0, up, r => loaded a b up r
  | t+1, up, r =>
    mixedWith (readRow (machine a b alt t) up) (readRow (machine a b alt t) (turn alt up))
      t r (share r)

def unitWeight (a : Bool) : ℕ := if a then 152 else 848
def target (a b : Bool) := unitWeight a * unitWeight b

def ceiling (a b alt up : Bool) :=
  let z := if alt then 0 else target a b
  if up then bias + (2147483648*(z+500))/1000000
  else (bias*1000000+2147483648*500-2147483648*z)/1000000

def report (a b alt up : Bool) : Bool := all (ceiling a b alt up) (machine a b alt 92 up) 243

theorem weight_le (a : Bool) (x : ℕ) : maskWeight x a ≤ maskWN x := by
  have h := mask_sum x
  cases a <;> simp only [maskWeight,Bool.false_eq_true,↓reduceIte] <;> omega

theorem mass_le (a b : Bool) (x : ℕ) : massNum a b x ≤ massDen a x :=
  Nat.mul_le_mul (weight_le a x) (weight_le b _)

theorem start_le (a b up : Bool) (x : ℕ) : start a b up x ≤ 4294968320 := by
  have h := mass_le a b (x%729)
  dsimp only [start,bias]
  split
  · by_cases he : massDen a (x%729) = 0
    · simp [he]
    have hl : (2147483648*massNum a b (x%729) + massDen a (x%729)-1) / massDen a (x%729)
        < 2147483649 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      omega
    omega
  · exact (Nat.sub_le _ _).trans (by decide)

theorem loaded_eq (a b up : Bool) : loaded a b up = packed 0 (start a b up) := by
  funext r
  have h (q : ℕ) : start a b up (r+243*q)<base := (start_le a b up _).trans_lt (by decide)
  rw [loaded,strip,strip,strip,copies,copies,copies,braid_eq
    (const_fits (h 0)) (const_fits (h 1)) (const_fits (h 2)),packed,layout]
  refine vec_congr fun j hj => ?_
  have hz : stride 0=1 := by decide
  have hm : (r+243*j)%729=(r+243*(j%3))%729 := by omega
  rw [hz,one_mul,Nat.mod_eq_of_lt hj]
  dsimp only [braided,start]
  rw [hm]
  split
  · rename_i hu
    rw [hu]
  split
  · rename_i hu
    rw [hu]
  · rw [show j%3=2 by omega]

theorem readRow_eq (v : Bool → ℕ → ℕ) (up : Bool) : readRow v up = v up := by
  cases up <;> simp [readRow,memo_eq]

theorem logical_le (a b alt : Bool) (t : ℕ) (up : Bool) (x : ℕ) :
    logical a b alt t up x ≤ 4294968320+3*t := by
  induction t generalizing x up with
  | zero => exact start_le a b up x
  | succ t ih =>
    rw [logical]
    exact (limit_scalar (share_le _) (fun i _ => ih up i) (fun i _ => ih (turn alt up) i) x).trans (by omega)

theorem machine_eq (a b alt : Bool) (t : ℕ) (ht : t≤92) (up : Bool) :
    machine a b alt t up = packed t (logical a b alt t up) := by
  induction t generalizing up with
  | zero =>
    funext r
    rw [machine,loaded_eq]
    rfl
  | succ t ih =>
    funext r
    have h (s : Bool) : ∀ i<177147, logical a b alt t s i < 8589934592 :=
      fun i _ => (logical_le a b alt t s i).trans_lt (by omega)
    rw [machine,readRow_eq,readRow_eq,ih (by omega),ih (by omega),
      mixedWith_eq t (h _) (h _) (share_le _)]
    unfold packed layout
    refine vec_congr fun j _ => ?_
    let x := r+243*(stride (t+1)*j%729)
    have hx : x%243=r%243 := by unfold x; omega
    have hs : share x = share r := by
      rw [share,share,←maskWN_mod x,←maskB_mod x,hx,maskB_mod,maskWN_mod]
    exact (congrArg (fun p => scalar (logical a b alt t up) (logical a b alt t (turn alt up)) p x) hs).symm

theorem report_bound {a b alt up : Bool} (h : report a b alt up)
    (x : ℕ) (hx : x<177147) (hs : x%3≠0) :
    logical a b alt 92 up x ≤ ceiling a b alt up := by
  have hu : ∀ a b t s, ceiling a b t s < Batch.high := by decide +kernel
  rw [report,machine_eq a b alt 92 le_rfl up] at h
  exact certify (hu _ _ _ _) (fun i _ => (logical_le a b alt 92 up i).trans_lt
    (by unfold Batch.high; omega)) h x hx hs

#print axioms report_bound
end CollatzLocal.TritCube.Path.Fan.Vector
end
