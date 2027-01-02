module
public import FanTwinQuadBounds
public import FanTidePackLogical

/-! The high-trit lift chooses its skip vector and its mark vector from
opposite signs. Each marked lane maximizes over three lifts. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
open Jet.High Batch
open Tide.Pack (share share_raw share_le)
open Tide.Pack.D13 (packed mixedWith mixedWith_eq scalar)
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1500000

def frame (sg : Bool) (t : ℕ) (flip : Bool) := packed t (logical sg t flip)

theorem advance_frame (sg flip : Bool) (t r : ℕ) (ht : t≤71) :
    Raw.mixed (frame sg t flip) (frame sg t (!flip)) t r (Tide.Pack.Raw.share r) =
      frame sg (t+1) flip r := by
  rw [share_raw]
  let f := logical sg t flip
  let g := logical sg t (!flip)
  have hb (b : Bool) : ∀ i<1594323, logical sg t b i < 8589934592 :=
    fun _ _ => (logical_le _ _ _ _).trans_lt (by omega)
  change mixedWith (packed t f) (packed t g) t r (share (r%243)) = _
  rw [mixedWith_eq t (hb flip) (hb (!flip)) (share_le _)]
  unfold frame packed layout
  refine vec_congr fun i _ => ?_
  let x := r+243*(stride (t+1)*i%6561)
  have hx : x%243=r%243 := by unfold x; omega
  change scalar f g (share (r%243)) x = logical sg (t+1) flip x
  rw [←hx]
  rfl

private theorem stripe9_eq (sg flip : Bool) (r : ℕ) :
    Raw.stripe9 sg flip r = vec 2187 (fun i => seed sg flip ((r+729*i)%2187)) := by
  let f := fun z (_i : ℕ) => seed sg flip (z%2187)
  let g := braided (f r) (f (r+729)) (f (r+1458))
  have hf (z : ℕ) : Fits 2187 (f z) := const_fits ((seed_le sg flip z).trans_lt (by decide))
  have hg : Fits (2187+4374) g := by
    intro i _
    dsimp only [g,braided,f]
    split
    · exact (seed_le sg flip _).trans_lt (by decide)
    · split <;> exact (seed_le sg flip _).trans_lt (by decide)
  rw [Raw.stripe9,seed_raw,seed_raw,seed_raw,copies,copies,copies]
  change crop 2187 (braid _ _ _) = _
  rw [braid_eq (hf r) (hf (r+729)) (hf (r+1458))]
  change crop 2187 (vec (2187+4374) g) = _
  rw [crop_vec (n:=2187) (m:=4374) hg]
  refine vec_congr fun i _ => ?_
  dsimp only [g,braided,f]
  split
  · rw [show (r+729*i)%2187 = r%2187 by omega]
  · split
    · rw [show (r+729*i)%2187 = (r+729)%2187 by omega]
    · rw [show (r+729*i)%2187 = (r+1458)%2187 by omega]

theorem frame0 (sg flip : Bool) (r : ℕ) : Raw.loaded sg flip r = frame sg 0 flip r := by
  have h (z : ℕ) : Fits 2187 (fun j => seed sg flip ((z+729*j)%2187)) :=
    fun _ _ => (seed_le sg flip _).trans_lt (by decide)
  rw [Raw.loaded,stripe9_eq,stripe9_eq,stripe9_eq,frame,packed,layout]
  change braid _ _ _ = _
  rw [braid_eq (h r) (h (r+243)) (h (r+486))]
  refine vec_congr fun i hi => ?_
  rw [show stride 0*i%6561 = i from by rw [show stride 0 = 1 from rfl,one_mul,Nat.mod_eq_of_lt hi],
    logical]
  dsimp only [braided]
  split
  · congr 2; omega
  · split <;> congr 2 <;> omega

theorem mod_eq (sg flip : Bool) (t x : ℕ) (hx : x%3≠0) :
    logical sg t flip (x%1594323) = logical sg t flip x := by
  cases t with
  | zero =>
    rw [logical,logical,Nat.mod_mod_of_dvd _ (by decide : 2187 ∣ 1594323)]
  | succ t =>
    rw [logical,logical]
    have ha : (2*(x%1594323))%1594323=2*x%1594323 := by omega
    have hb : (2*(x%1594323)-1)/3%531441=(2*x-1)/3%531441 := by
      rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self (2*x-1)]
      exact congrArg (· / 3) (show (2*(x%1594323)-1)%1594323=(2*x-1)%1594323 by omega)
    have hc : x%1594323%9=x%9 := by omega
    have hd : x%1594323%243=x%243 := by omega
    norm_num only [show (3:ℕ)^13=1594323 from rfl,show (3:ℕ)^12=531441 from rfl,
      ha,hb,hc,hd]

theorem cover {sg flip : Bool} {t : ℕ} (ht : t≤71)
    (h : ∀ r, r<243 → r%3≠0 → Tide.Pack.Raw.test (peak sg) (frame sg t flip r) = true)
    (x : ℕ) (hx : x%3≠0) : logical sg t flip x ≤ peak sg := by
  let y := x%1594323
  let r := y%243
  let i := y/243
  have ht' : r<243 := Nat.mod_lt _ (by decide)
  have hs : r%3≠0 := by change x%1594323%243%3≠0; omega
  have hi : i<6561 := by change x%1594323/243<6561; omega
  let f := fun j => logical sg t flip (r+243*(stride t*j%6561))
  have hf : ∀ j<6561, f j<high := fun _ _ => (logical_le _ _ _ _).trans_lt
    (by unfold high;omega)
  have hc : peak sg<high := by cases sg <;> decide
  have hk := Jet.Mid.test_le hc hf (h _ ht' hs) (Jet.High.offset t i) (Nat.mod_lt _ (by decide))
  have he : stride t*Jet.High.offset t i%6561=i :=
    Eq.trans (stride_offset t i) (Nat.mod_eq_of_lt hi)
  dsimp only [f] at hk
  rw [he,show r+243*i=y from Nat.mod_add_div _ _] at hk
  exact (mod_eq sg flip t x hx).symm.trans_le hk

#print axioms advance_frame
#print axioms frame0
#print axioms cover
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
end
