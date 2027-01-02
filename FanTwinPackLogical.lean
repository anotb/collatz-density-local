module
public import FanTwinPackBounds
public import FanTidePackLogical

/-! The high-trit lift chooses its skip vector and its mark vector from
opposite signs. Each marked lane maximizes over three lifts. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
open Jet.High Batch
open Tide.Pack (share share_raw share_le)
open Tide.Pack.D16 (packed mixedWith mixedWith_eq scalar)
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
  have hb (b : Bool) : ∀ i<43046721, logical sg t b i < 8589934592 :=
    fun _ _ => (logical_le _ _ _ _).trans_lt (by omega)
  change mixedWith (packed t f) (packed t g) t r (share (r%243)) = _
  rw [mixedWith_eq t (hb flip) (hb (!flip)) (share_le _)]
  unfold frame packed layout
  refine vec_congr fun i _ => ?_
  let x := r+6561*(stride (t+1)*i%6561)
  have hx : x%243=r%243 := by unfold x; omega
  change scalar f g (share (r%243)) x = logical sg (t+1) flip x
  rw [←hx]
  rfl

theorem frame0 (sg flip : Bool) (r : ℕ) : Raw.loaded sg flip r = frame sg 0 flip r := by
  rw [Raw.loaded,seed_raw,copies,frame,packed,layout]
  refine vec_congr fun i _ => ?_
  rw [logical]
  congr 1
  omega

theorem mod_eq (sg flip : Bool) (t x : ℕ) (hx : x%3≠0) :
    logical sg t flip (x%43046721) = logical sg t flip x := by
  cases t with
  | zero =>
    rw [logical,logical,Nat.mod_mod_of_dvd _ (by decide : 2187 ∣ 43046721)]
  | succ t =>
    rw [logical,logical]
    have ha : (2*(x%43046721))%43046721=2*x%43046721 := by omega
    have hb : (2*(x%43046721)-1)/3%14348907=(2*x-1)/3%14348907 := by
      rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self (2*x-1)]
      exact congrArg (· / 3) (show (2*(x%43046721)-1)%43046721=(2*x-1)%43046721 by omega)
    have hc : x%43046721%9=x%9 := by omega
    have hd : x%43046721%243=x%243 := by omega
    norm_num only [show (3:ℕ)^16=43046721 from rfl,show (3:ℕ)^15=14348907 from rfl,
      ha,hb,hc,hd]

theorem cover {sg flip : Bool} {t : ℕ} (ht : t≤71)
    (h : ∀ r, r<6561 → r%3≠0 → Tide.Pack.Raw.test (peak sg) (frame sg t flip r) = true)
    (x : ℕ) (hx : x%3≠0) : logical sg t flip x ≤ peak sg := by
  let y := x%43046721
  let r := y%6561
  let i := y/6561
  have ht' : r<6561 := Nat.mod_lt _ (by decide)
  have hs : r%3≠0 := by change x%43046721%6561%3≠0; omega
  have hi : i<6561 := by change x%43046721/6561<6561; omega
  let f := fun j => logical sg t flip (r+6561*(stride t*j%6561))
  have hf : ∀ j<6561, f j<high := fun _ _ => (logical_le _ _ _ _).trans_lt
    (by unfold high;omega)
  have hc : peak sg<high := by cases sg <;> decide
  have hk := Jet.Mid.test_le hc hf (h _ ht' hs) (Jet.High.offset t i) (Nat.mod_lt _ (by decide))
  have he : stride t*Jet.High.offset t i%6561=i :=
    Eq.trans (stride_offset t i) (Nat.mod_eq_of_lt hi)
  dsimp only [f] at hk
  rw [he,show r+6561*i=y from Nat.mod_add_div _ _] at hk
  exact (mod_eq sg flip t x hx).symm.trans_le hk

#print axioms advance_frame
#print axioms frame0
#print axioms cover
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
end
