module
public import FanTideMoment
public import FanTideMomentData
public import FanVectorSignal

/-! Ten-trit states in the 729-lane representation. A copy contains
    three periods. Collapse the omitted trit before the signed blend. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Cold
open Batch (repeatOnes vec copies const_fits vec_congr base high)
open ShiftBatch (peak)
open CollatzLocal.TritCube.Path.Fan.Vector
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 150000

def roll (t h x : ℕ) := rotate 729 (Fan.Vector.offset t h) x
def collapse (t x : ℕ) :=
  peak 729 x (peak 729 (roll t 81 x) (roll t 162 x))

def lower (f : ℕ → ℕ) (i : ℕ) := f (i%59049)
def upper (f : ℕ → ℕ) (i : ℕ) := Tide.Pack.lifts 10 f (i%19683)

theorem roll_eq {f : ℕ → ℕ} (hf : Batch.Fits 729 f) (t h : ℕ) :
    roll t h (layout t f) = layout t (fun j => f ((j+h)%729)) := by
  have hv : Batch.Fits 729 (fun i => f (stride t * i%729)) :=
    fun _ _ => hf _ (Nat.mod_lt _ (by decide))
  have hk : Fan.Vector.offset t h ≤ 729 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  rw [roll,layout,rotate_eq hv hk,layout]
  refine vec_congr fun j _ => congrArg f ?_
  rw [Nat.mul_mod_mod,mul_add]
  exact (Nat.mod_modEq _ _).symm.add (stride_offset t h)

theorem collapse_index (f : ℕ → ℕ) (r i : ℕ) :
    max (lower f (r+243*i)) (max (lower f (r+243*((i+81)%729)))
      (lower f (r+243*((i+162)%729)))) = upper f (r+243*i) := by
  simp only [lower,upper,Tide.Pack.lifts]
  change max (f ((r+243*i)%59049)) (max (f ((r+243*((i+81)%729))%59049))
      (f ((r+243*((i+162)%729))%59049))) =
      max (f ((r+243*i)%19683)) (max (f (19683+((r+243*i)%19683)))
        (f (39366+((r+243*i)%19683))))
  let j := (r+243*i)%19683
  rcases (show (r+243*i)%59049=j ∨ (r+243*i)%59049=19683+j ∨
      (r+243*i)%59049=39366+j by unfold j; omega) with hi|hi|hi
  · have h1 : (r+243*((i+81)%729))%59049 = 19683+j := by unfold j at *; omega
    have h2 : (r+243*((i+162)%729))%59049 = 39366+j := by unfold j at *; omega
    rw [hi,h1,h2]
  · have h1 : (r+243*((i+81)%729))%59049 = 39366+j := by unfold j at *; omega
    have h2 : (r+243*((i+162)%729))%59049 = j := by unfold j at *; omega
    rw [hi,h1,h2]
    unfold j
    omega
  · have h1 : (r+243*((i+81)%729))%59049 = j := by unfold j at *; omega
    have h2 : (r+243*((i+162)%729))%59049 = 19683+j := by unfold j at *; omega
    rw [hi,h1,h2]
    unfold j
    omega

theorem collapse_eq {f : ℕ → ℕ} (hf : ∀ i, f i<high) (t r : ℕ) :
    collapse t (packed t (lower f) r) = packed t (upper f) r := by
  let g := fun j => lower f (r+243*j)
  let a := fun i => g (stride t*i%729)
  let b := fun i => g ((stride t*i%729+81)%729)
  let c := fun i => g ((stride t*i%729+162)%729)
  have ha : ∀ i<729, a i < high := fun _ _ => hf _
  have hb : ∀ i<729, b i < high := fun _ _ => hf _
  have hc : ∀ i<729, c i < high := fun _ _ => hf _
  have hd : ∀ i<729, max (b i) (c i) < high := fun i hi => max_lt (hb i hi) (hc i hi)
  have hg : Batch.Fits 729 g := fun i _ => (hf _).trans (by decide)
  change collapse t (layout t g) = _
  rw [collapse,roll_eq hg,roll_eq hg]
  change peak 729 (vec 729 a) (peak 729 (vec 729 b) (vec 729 c)) = _
  rw [lane_peak hb hc,lane_peak ha hd,packed,layout]
  exact vec_congr fun i _ => collapse_index f r (stride t*i%729)

def strip (k : ℕ) (up : Bool) (r q : ℕ) :=
  seed k up ((r+243*q)%729) * repeatOnes 243

def start (k : ℕ) (up : Bool) (r : ℕ) :=
  braid (strip k up r 0) (strip k up r 1) (strip k up r 2)

def machine (k : ℕ) (up : Bool) : ℕ → ℕ → ℕ
  | 0, r => start k up r
  | t+1, r =>
    let v := memo (machine k up t)
    mixedWith v (fun i => collapse t (v i)) t r (Tide.Pack.share (r%243))

theorem start_eq (k : ℕ) (up : Bool) :
    start k up = packed 0 (lower (logical 10 (params k up) 0)) := by
  funext r
  have h (q : ℕ) : seed k up ((r+243*q)%729)<base :=
    (seed_le k up _).trans_lt (by decide)
  rw [start,strip,strip,strip,copies,copies,copies,braid_eq
    (const_fits (h 0)) (const_fits (h 1)) (const_fits (h 2)),packed,layout]
  refine vec_congr fun j hj => ?_
  have hz : stride 0=1 := by decide
  have hm : (r+243*j)%729=(r+243*(j%3))%729 := by omega
  rw [hz,one_mul,Nat.mod_eq_of_lt hj]
  dsimp only [braided,lower,logical,params]
  rw [Nat.mod_mod_of_dvd _ (by decide : 729 ∣ 59049),hm]
  split
  · rename_i hu
    rw [hu]
  split
  · rename_i hu
    rw [hu]
  · rw [show j%3=2 by omega]

theorem scalar_eq (k t : ℕ) (up : Bool) (x r : ℕ) (hx : x%243=r%243) :
    scalar (lower (logical 10 (params k up) t)) (upper (logical 10 (params k up) t))
      (Tide.Pack.share (r%243)) x = lower (logical 10 (params k up) (t+1)) x := by
  let f := logical 10 (params k up) t
  have ha : (2*x%177147)%59049=2*(x%59049)%59049 := by omega
  have hb : (x%59049)%9=x%9 := by omega
  have hc : (x%59049)%243=r%243 := by omega
  simp only [scalar,lower,logical,params]
  change (if x%9=2 ∨ x%9=8 then
      Jet.High.numerator (Tide.Pack.share (r%243)) (f ((2*x%177147)%59049))
        (Fan.Vector.lifts (upper f) ((2*x-1)/3%59049)) / 1073741824
      else f ((2*x%177147)%59049)) =
      if (x%59049)%9=2 ∨ (x%59049)%9=8 then
        Jet.High.numerator (Tide.Pack.share ((x%59049)%243)) (f (2*(x%59049)%59049))
          (Tide.Pack.lifts 10 f ((2*(x%59049)-1)/3%19683)) / 1073741824
      else f (2*(x%59049)%59049)
  rw [ha,hb,hc]
  split
  · have hm : Fan.Vector.lifts (upper f) ((2*x-1)/3%59049) =
        Tide.Pack.lifts 10 f ((2*(x%59049)-1)/3%19683) := by
      let j := (2*x-1)/3%59049
      let i := (2*(x%59049)-1)/3%19683
      have he : j%19683=i := by unfold j i; omega
      have hg : (59049+j)%19683=i := by omega
      have hh : (118098+j)%19683=i := by omega
      change max (upper f j) (max (upper f (59049+j)) (upper f (118098+j))) = _
      rw [upper,upper,upper,he,hg,hh,max_self,max_self]
    rw [hm]
  · rfl

theorem machine_eq (k : ℕ) (up : Bool) (t : ℕ) (ht : t≤24) :
    machine k up t = packed t (lower (logical 10 (params k up) t)) := by
  induction t with
  | zero =>
    funext r
    rw [machine,start_eq]
  | succ t ih =>
    let f := logical 10 (params k up) t
    have h (i : ℕ) : f i < 8589934592 := (logical_le 10 k up t i).trans_lt (by omega)
    have hh : ∀ i, f i<high := fun i => (h i).trans (by decide)
    have hf : ∀ i<177147, lower f i<8589934592 := fun _ _ => h _
    have hg : ∀ i<177147, upper f i<8589934592 :=
      fun _ _ => max_lt (h _) (max_lt (h _) (h _))
    funext r
    rw [machine]
    rw [memo_eq,ih (by omega)]
    have he : (fun i => collapse t (packed t (lower f) i)) = packed t (upper f) :=
      funext (collapse_eq hh t)
    rw [he,mixedWith_eq t hf hg (share_le _)]
    unfold packed layout
    refine vec_congr fun j _ => ?_
    exact scalar_eq k t up _ r (by omega)

def checks (k : ℕ) (up : Bool) : ℕ → Bool
  | 0 => true
  | t+1 => test (coldCap k up t) (machine k up t 146) && checks k up t

theorem checks_spec {k t : ℕ} {up : Bool} (h : checks k up t) (i : ℕ) (hi : i<t) :
    test (coldCap k up i) (machine k up i 146) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [checks,Bool.and_eq_true] at h
    by_cases he : i=t
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem candidate {k t x : ℕ} {up : Bool} (h : checks k up 25) (ht : t<25) (hr : x%243=146) :
    logical 10 (params k up) t (x%3^10) ≤ coldCap k up t := by
  have hc := checks_spec h t ht
  rw [machine_eq k up t (by omega)] at hc
  have hu : coldCap k up t<high := (coldCap_le _ _ _).trans (by decide)
  let f := logical 10 (params k up) t
  have hf : ∀ j<729, lower f (146+243*(stride t*j%729)) < high :=
    fun j _ => (logical_le 10 k up t _).trans_lt (by unfold high; omega)
  let i := x/243
  have hj : Fan.Vector.offset t i < 729 := Nat.mod_lt _ (by decide)
  have he := test_le hu hf hc (Fan.Vector.offset t i) hj
  have hk : stride t*Fan.Vector.offset t i%729 = i%729 := stride_offset t i
  have hx : (146+243*(i%729))%59049=x%59049 := by unfold i; omega
  change f (x%59049) ≤ _
  rw [hk,lower,hx] at he
  exact he

#print axioms candidate
end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Cold
end
