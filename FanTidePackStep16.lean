module
public import FanJetHighGather
public import FanTidePackBounds
public import FanTidePackRaw

/-! One packed 16-trit update. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.D16
open Jet.High
open Batch
set_option maxHeartbeats 200000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000

def memo (get : ℕ → ℕ) : ℕ → ℕ
  | 0 => get 0
  | r+1 => get (r+1)

def grab (get : ℕ → ℕ) (t z q : ℕ) : ℕ :=
  let u := stride t * q
  let v := get (z+2187*(u%3))
  rotate 2187 (Jet.High.offset t (u/3)%2187) (fold3 v)

def project (get : ℕ → ℕ) (t z : ℕ) : ℕ :=
  braid (grab get t z 0) (grab get t z 1) (grab get t z 2)

def mixedWith (get marked : ℕ → ℕ) (t r p : ℕ) : ℕ :=
  let k := Jet.High.offset t (2*r/6561)
  let x := rotate 6561 k (get (2*r%6561))
  if r%9 = 2 ∨ r%9 = 8 then
    let y := rotate 6561 k (project marked t ((2*r-1)/3%2187))
    blend 6561 p x y
  else x

def mixed (get : ℕ → ℕ) := mixedWith get get
def packed (t : ℕ) (f : ℕ → ℕ) (r : ℕ) := layout t (fun j => f (r+6561*j))
def lifts (f : ℕ → ℕ) (i : ℕ) := max (f i) (max (f (14348907+i)) (f (28697814+i)))

theorem memo_eq (get : ℕ → ℕ) : memo get = get := by
  funext j
  cases j <;> rfl

theorem unit_stride (t : ℕ) : stride t % 3 ≠ 0 := by
  have h := stride_offset t 1
  have h' := h.of_dvd (by decide : 3 ∣ 6561)
  unfold Nat.ModEq at h'
  intro he
  rw [Nat.mul_mod,he,zero_mul] at h'
  exact (by decide : 0%3 ≠ 1%3) h'

theorem permute_lifts (g : ℕ → ℕ) (t i : ℕ) :
    folded (fun j => g (stride t*j%6561)) i = folded g (stride t*i%2187) := by
  have he := unit_stride t
  dsimp only [folded]
  rw [mul_add,mul_add (stride t) 4374,mul_comm _ 2187,mul_comm _ 4374]
  generalize stride t * i = a
  generalize stride t = e at *
  rcases (show e%3=1 ∨ e%3=2 by omega) with he|he <;>
    rcases (show a%6561=a%2187 ∨ a%6561=2187+a%2187 ∨ a%6561=4374+a%2187 by omega) with hu|hu|hu
  all_goals
    first
      | have h1 : (2187*e+a)%6561=a%2187 := by omega
      | have h1 : (2187*e+a)%6561=2187+a%2187 := by omega
      | have h1 : (2187*e+a)%6561=4374+a%2187 := by omega
    first
      | have h2 : (4374*e+a)%6561=a%2187 := by omega
      | have h2 : (4374*e+a)%6561=2187+a%2187 := by omega
      | have h2 : (4374*e+a)%6561=4374+a%2187 := by omega
    rw [hu,h1,h2] <;> omega

def channel (t : ℕ) (f : ℕ → ℕ) (z q i : ℕ) :=
  lifts f (z+2187*((stride t * (3*i+q))%6561))

theorem grab_eq {f : ℕ → ℕ} {z : ℕ} (hf : ∀ i<43046721, f i < high) (hz : z < 2187) (t q : ℕ) :
    grab (packed t f) t z q = vec 2187 (channel t f z q) := by
  let u := stride t * q
  let c := u/3
  let r := z+2187*(u%3)
  let k := Jet.High.offset t c%2187
  let g := fun j => f (r+6561*j)
  let w := fun j => g (stride t*j%6561)
  have hg (i : ℕ) (hi : i < 6561) : g i < high := by
    apply hf
    dsimp [r]
    omega
  have hw (i : ℕ) (_ : i<6561) : w i < high := hg _ (Nat.mod_lt _ (by decide))
  have ft : Fits 2187 (folded w) := by
    intro j hj
    exact (max_lt (hw j (by omega)) (max_lt (hw (2187+j) (by omega))
      (hw (4374+j) (by omega)))).trans (by decide)
  have hk : k ≤ 2187 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  change rotate 2187 k (fold3 (vec 6561 w)) = _
  rw [fold3_eq hw,rotate_eq ft hk]
  refine vec_congr fun i _ => ?_
  change folded (fun j => g (stride t*j%6561)) _ = _
  rw [permute_lifts]
  have h₁ : stride t * k ≡ c [MOD 2187] :=
    ((Nat.mod_modEq _ _).mul_left _).trans ((stride_offset t c).of_dvd (by decide))
  have h₂ : stride t * ((i+k)%2187)%2187 = (stride t*i+c)%2187 := by
    rw [Nat.mul_mod_mod,mul_add]
    exact h₁.add_left _
  have h₃ : r+6561*((stride t*i+c)%2187) = z+2187*((stride t*(3*i+q))%6561) := by
    rw [mul_add,mul_left_comm (stride t) 3]
    change r+6561*((stride t*i+c)%2187) = z+2187*((3*(stride t*i)+u)%6561)
    dsimp only [r,c]
    omega
  rw [h₂]
  unfold folded channel lifts
  dsimp only [g]
  rw [h₃,show ∀ a : ℕ, r+6561*(2187+a)=14348907+(r+6561*a) by intro; omega,
    show ∀ a : ℕ, r+6561*(4374+a)=28697814+(r+6561*a) by intro; omega,h₃]

theorem lift_bound {f : ℕ → ℕ} {v : ℕ} (hf : ∀ i<43046721, f i<v)
    (j : ℕ) (hj : j<14348907) : lifts f j < v :=
  max_lt (hf j (by omega)) (max_lt (hf (14348907+j) (by omega)) (hf (28697814+j) (by omega)))

theorem project_eq {f : ℕ → ℕ} {z : ℕ} (hf : ∀ i<43046721, f i < high) (hz : z < 2187) (t : ℕ) :
    project (packed t f) t z = layout t (fun j => lifts f (z+2187*j)) := by
  have hm (q : ℕ) : Fits 2187 (channel t f z q) := by
    intro i _
    exact (lift_bound hf (z+2187*((stride t*(3*i+q))%6561)) (by omega)).trans (by decide)
  rw [project,grab_eq hf hz,grab_eq hf hz,grab_eq hf hz,braid_eq (hm _) (hm _) (hm _),layout]
  refine vec_congr fun i _ => ?_
  dsimp only [braided,channel]
  split
  · rw [show 3*(i/3)+0=i by omega]
  split
  · rw [show 3*(i/3)+1=i by omega]
  · rw [show 3*(i/3)+2=i by omega]

def scalar (f g : ℕ → ℕ) (p x : ℕ) :=
  let a := f (2*x%43046721)
  if x%9=2 ∨ x%9=8 then numerator p a (lifts g ((2*x-1)/3%14348907)) / 1073741824
  else a

theorem mixedWith_eq {f g : ℕ → ℕ} {p r : ℕ} (t : ℕ)
    (hf : ∀ i<43046721, f i<8589934592) (hg : ∀ i<43046721, g i<8589934592)
    (hp : p≤1073741824) :
    mixedWith (packed t f) (packed t g) t r p = packed (t+1) (scalar f g p) r := by
  have hf' : Fits 6561 (fun i => f (2*r%6561+6561*i)) :=
    fun i hi => (hf _ (by omega)).trans (by decide)
  have hg' : Fits 6561 (fun i => lifts g ((2*r-1)/3%2187+2187*i)) :=
    fun i hi => (lift_bound hg _ (by omega)).trans (by decide)
  have hh : ∀ i<43046721, g i < high := fun i hi => (hg i hi).trans (by decide)
  have hx (j : ℕ) : 2*r%6561+6561*((2*(stride (t+1)*j%6561)+2*r/6561)%6561)
      = 2*(r+6561*(stride (t+1)*j%6561))%43046721 := by omega
  have he (j : ℕ) : (r+6561*(stride (t+1)*j%6561))%9=r%9 := by omega
  unfold mixedWith
  dsimp only [packed]
  rw [double_step t (2*r/6561) hf']
  by_cases h : r%9=2 ∨ r%9=8
  · have hr : 2*r%6561≠0 := by omega
    have hcarry : (2*r-1)/3/2187=2*r/6561 := by
      rw [Nat.div_div_eq_div_mul]
      omega
    have hy (j : ℕ) : (2*r-1)/3%2187+2187*((2*(stride (t+1)*j%6561)+2*r/6561)%6561)
        = (2*(r+6561*(stride (t+1)*j%6561))-1)/3%14348907 := by omega
    have hx' : ∀ j<6561, f (2*r%6561+6561*((2*(stride (t+1)*j%6561)+2*r/6561)%6561)) < 8589934592 :=
      fun _ _ => hf _ (by omega)
    have hy' : ∀ j<6561, lifts g ((2*r-1)/3%2187+2187*((2*(stride (t+1)*j%6561)+2*r/6561)%6561)) < 8589934592 :=
      fun _ _ => lift_bound hg _ (by omega)
    rw [ite_eq_left h,project_eq hh (Nat.mod_lt _ (by decide)),
      double_step t (2*r/6561) hg',layout,layout,blend_eq hp hx' hy',layout]
    refine vec_congr fun j _ => ?_
    dsimp only [scalar]
    rw [hx,hy,he,ite_eq_left h]
  · rw [ite_eq_right h,layout,layout]
    refine vec_congr fun j _ => ?_
    dsimp only [scalar]
    rw [hx,he,ite_eq_right h]


def frame (u : ℕ) (up : Bool) (t : ℕ) := packed t (logical 16 (params u up) t)

theorem bound (u : ℕ) (up : Bool) (t : ℕ) (ht : t≤71) :
    ∀ i<43046721, logical 16 (params u up) t i < 8589934592 :=
  fun _ _ => (logical_le _ _ _ _ _).trans_lt (by omega)

theorem step (u : ℕ) (up : Bool) (t r : ℕ) (ht : t≤71) :
    Raw.mixed 16 (frame u up t) t r (share (r%243)) = frame u up (t+1) r := by
  let f := logical 16 (params u up) t
  change mixedWith (packed t f) (packed t f) t r (share (r%243)) = _
  rw [mixedWith_eq t (bound u up t ht) (bound u up t ht) (share_le _)]
  unfold frame packed layout
  refine vec_congr fun i _ => ?_
  let x := r+6561*(stride (t+1)*i%6561)
  have hx : x%243=r%243 := by unfold x; omega
  change scalar f f (share (r%243)) x = logical 16 (params u up) (t+1) x
  rw [←hx]
  rfl

theorem mod_eq (u : ℕ) (up : Bool) (t x : ℕ) (hx : x%3≠0) :
    logical 16 (params u up) t (x%43046721) = logical 16 (params u up) t x := by
  cases t with
  | zero =>
    rw [logical,logical,Nat.mod_mod_of_dvd _ (by decide : 729 ∣ 43046721)]
  | succ t =>
    rw [logical,logical]
    have ha : (2*(x%43046721))%43046721=2*x%43046721 := by omega
    have hb : (2*(x%43046721)-1)/3%14348907=(2*x-1)/3%14348907 := by
      rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self (2*x-1)]
      exact congrArg (· / 3) (show (2*(x%43046721)-1)%43046721=(2*x-1)%43046721 by omega)
    have hc : x%43046721%9=x%9 := by omega
    have hd : x%43046721%243=x%243 := by omega
    norm_num only [show (3:ℕ)^16=43046721 from rfl,show (3:ℕ)^(16-1)=14348907 from rfl,
      ha,hb,hc,hd]

#print axioms step
#print axioms mod_eq
end CollatzLocal.TritCube.Path.Fan.Tide.Pack.D16
end
