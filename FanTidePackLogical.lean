module
public import FanTidePackStep13
public import FanTidePackStep16
public import FanJetMidSignal

/-! Scalar meaning of the checkpoints, including all unobserved high digits. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
open Jet.High Batch
set_option maxHeartbeats 36000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1500000

def Correct (u : ℕ) (up : Bool) :=
  ∀ i : Fin 729, Raw.seed u up.toNat i = seed u up i

instance (u : ℕ) (up : Bool) : Decidable (Correct u up) := by
  unfold Correct
  infer_instance

theorem correct1m : Correct 1 false := by decide +kernel
theorem correct1p : Correct 1 true := by decide +kernel
theorem correct2m : Correct 2 false := by decide +kernel
theorem correct3m : Correct 3 false := by decide +kernel
theorem correct3p : Correct 3 true := by decide +kernel

private theorem shares : ∀ i : Fin 243, Raw.share i = share i := by decide +kernel

theorem share_raw (r : ℕ) : Raw.share r = share (r%243) := by
  have h : Raw.share (r%243) = share (r%243) := shares ⟨_,Nat.mod_lt _ (by decide)⟩
  rwa [Raw.share,Nat.mod_mod] at h

theorem seed_raw {u : ℕ} {up : Bool} (ok : Correct u up) (r : ℕ) :
    Raw.seed u up.toNat r = seed u up (r%729) := by
  have h : Raw.seed u up.toNat (r%729) = seed u up (r%729) := ok ⟨_,Nat.mod_lt _ (by decide)⟩
  rwa [Raw.seed,Nat.mod_mod] at h

def Supported (d : ℕ) : Prop := d=13 ∨ d=16

def frame (d u : ℕ) (up : Bool) (t r : ℕ) :=
  layout t (fun j => logical d (params u up) t (r+Raw.rows d*j))

theorem advance_frame {d u : ℕ} {up : Bool} (hd : Supported d) (t r : ℕ) (ht : t≤71) :
    Raw.mixed d (frame d u up t) t r (Raw.share r) = frame d u up (t+1) r := by
  rw [share_raw]
  rcases hd with rfl|rfl
  · exact D13.step u up t r ht
  · exact D16.step u up t r ht

theorem frame0 {d u : ℕ} {up : Bool} (hd : Supported d) (ok : Correct u up) (r : ℕ) :
    Raw.loaded d u up.toNat r = frame d u up 0 r := by
  rcases hd with rfl|rfl
  · have h (z : ℕ) : Fits 2187 (fun _ => seed u up (z%729)) :=
      const_fits ((seed_le u up _).trans_lt (by decide))
    rw [Raw.loaded,ite_eq_right (by decide : (13:ℕ)≠16),seed_raw ok,seed_raw ok,seed_raw ok,
      copies,copies,copies]
    change braid _ _ _ = _
    rw [braid_eq (h r) (h (r+243)) (h (r+486)),frame,layout]
    refine vec_congr fun i hi => ?_
    rw [show stride 0 * i % 6561 = i from by rw [show stride 0 = 1 from rfl,one_mul,Nat.mod_eq_of_lt hi],
      show Raw.rows 13 = 243 from rfl,logical]
    dsimp only [params,braided]
    split
    · rw [show (r+243*i)%729=r%729 by omega]
    · split
      · rw [show (r+243*i)%729=(r+243)%729 by omega]
      · rw [show (r+243*i)%729=(r+486)%729 by omega]
  · rw [Raw.loaded,ite_eq_left rfl,seed_raw ok,copies,frame,layout]
    refine vec_congr fun i _ => ?_
    rw [logical, show Raw.rows 16 = 6561 from rfl]
    dsimp only [params]
    congr 1
    omega

theorem cover {d u : ℕ} {up : Bool} (hd : Supported d) (t : ℕ) (ht : t≤71)
    {cap : ℕ} (hc : cap<high)
    (h : ∀ r, r<Raw.rows d → r%3≠0 → Raw.test cap (frame d u up t r) = true)
    (x : ℕ) (hx : x%3≠0) : logical d (params u up) t x ≤ cap := by
  let y := x%3^d
  let r := y%Raw.rows d
  let i := y/Raw.rows d
  have ht' : r<Raw.rows d := Nat.mod_lt _ (by unfold Raw.rows; exact pow_pos (by decide) _)
  have hs : r%3≠0 := by
    rcases hd with rfl|rfl
    · change x%1594323%243%3≠0
      omega
    · change x%43046721%6561%3≠0
      omega
  have hi : i<6561 := by
    rcases hd with rfl|rfl
    · change x%1594323/243<6561
      omega
    · change x%43046721/6561<6561
      omega
  let f := fun j => logical d (params u up) t (r+Raw.rows d*(stride t*j%6561))
  have hf : ∀ j<6561, f j<high := fun _ _ => (logical_le _ _ _ _ _).trans_lt
    (by unfold high;omega)
  have hk := Jet.Mid.test_le hc hf (h _ ht' hs) (Jet.High.offset t i) (Nat.mod_lt _ (by decide))
  have he : stride t*Jet.High.offset t i%6561=i :=
    Eq.trans (stride_offset t i) (Nat.mod_eq_of_lt hi)
  dsimp only [f] at hk
  rw [he,show r+Raw.rows d*i=y from Nat.mod_add_div _ _] at hk
  rcases hd with rfl|rfl
  · exact (D13.mod_eq u up t x hx).symm.trans_le hk
  · exact (D16.mod_eq u up t x hx).symm.trans_le hk

#print axioms correct1m
#print axioms correct1p
#print axioms correct2m
#print axioms correct3m
#print axioms correct3p
#print axioms frame0
#print axioms advance_frame
#print axioms cover
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
end
