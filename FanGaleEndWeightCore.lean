module
public import FanGaleDefs
public import FanTideMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A direct enclosure for the log weight at a terminal word.
    The starting weight in the denominator is fixed throughout. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale.End
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 85000

def logData : ℕ := 0x2700640030a280028b58800aa8e2000e55c400805dc001b91dc005bd25002625f00081030000fd73c009a98c002984700041e1c002147e4006e06c0014753c00851d70029617800369fd0029f63c00968c20014f8d80086e02001c4318006715c0023e65c00a4054000c186000a197b002ab3c8003d5840020076000748a50015a418009898300213120003d1c70025d5d800a10ee001077c00088601001a5154005312d0021b75c00ab46c000fb86c00a357c0025c2e400542170021287400790c5001764b8008c1ac00243060003a2290027c58400a80c3000f062000849c9001b01d8005e9080025e61c0084064000e07480099d800026f3940049daf0021c7ac0068c650013047c00865d100282100003a5e00028f6240095097001477e40083206001db2e0005f14f0022f65800
def index (x : ℕ) := (logData >>> (10*(x%243)))%1024
def seed (x : ℕ) := 256*index x

theorem integerCheck : ∀ i : Fin 243,
    (4*maskWN i)^256 ≤ 2^(index i)*1209631512^256 := by decide +kernel

theorem entry : maskWN 146 = 1209631512 := by decide +kernel

noncomputable def score (x t : ℕ) :=
  mean maskLaw x t (fun w => lg (maskW (walk x w)/1209631512))

theorem score_step (x t : ℕ) :
    score x (t+1) = maskLaw x false * score (move x false) t +
      maskLaw x true * score (move x true) t := by
  rw [score,mean_step]
  rfl

theorem initial (x : ℕ) (hx : x%3≠0) : 65536*(2+score x 0) ≤ (seed x:ℝ) := by
  have h : (4*maskWN x)^256 ≤ 2^(index x)*1209631512^256 := by
    have H := integerCheck ⟨x%243,Nat.mod_lt _ (by decide)⟩
    change (4*maskWN (x%243))^256 ≤ 2^(index (x%243))*1209631512^256 at H
    rw [maskWN_mod,show index (x%243)=index x by rw [index,index,Nat.mod_mod]] at H
    exact H
  have hr : ((2:ℝ)^2*maskW x)^256 ≤ 2^(index x)*(1209631512:ℝ)^256 := by
    rw [show (2:ℝ)^2=4 by norm_num,maskW]
    exact_mod_cast h
  have hp := maskW_pos x hx
  have hl : lg (((2:ℝ)^2*maskW x)^256) ≤ lg (2^(index x)*(1209631512:ℝ)^256) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hr) (Real.log_nonneg (by norm_num))
  rw [lg_pow,lg_mul (by norm_num) hp.ne',lg_pow,lg_mul (by positivity) (by positivity),
    lg_pow,lg_pow,lg_two] at hl
  have hs : score x 0 = lg (maskW x) - lg 1209631512 := by
    simp only [score,mean,words,Finset.sum_singleton,prob,mass,walk,one_mul]
    exact lg_divide hp (by norm_num)
  rw [hs,seed,Nat.cast_mul]
  push_cast at hl ⊢
  linarith only [hl]

def fee (d : ℕ) (v : ℕ → ℕ) (x : ℕ) :=
  let a := v (2*x%3^d)
  if x%9=2 ∨ x%9=8 then
    (maskA x * a + maskB x * Pack.lifts d v ((2*x-1)/3%3^(d-1)) + maskWN x - 1) / maskWN x
  else a

def Holds (d t : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ x, x%3≠0 → 65536*(2+score x t) ≤ (v (x%3^d):ℝ)

theorem seed_holds {d : ℕ} (hd : 6≤d) : Holds d 0 seed := by
  intro x hx
  have he : seed (x%3^d)=seed x := by
    simp only [seed,index,Nat.mod_mod_of_dvd _ (show 243 ∣ 3^d from pow_dvd_pow 3 (by omega : 5≤d))]
  rw [he]
  exact initial x hx

theorem pay (d : ℕ) (v : ℕ → ℕ) (r : ℕ) (hr : r%3≠0) :
    maskLaw r false * (v (2*r%3^d):ℝ) +
      maskLaw r true * (Pack.lifts d v ((2*r-1)/3%3^(d-1)):ℝ) ≤ (fee d v r:ℝ) := by
  rw [maskLaw_expect_le r hr,maskA_mod,maskB_mod,maskW]
  suffices maskA r*v (2*r%3^d) + maskB r*Pack.lifts d v ((2*r-1)/3%3^(d-1)) ≤
      fee d v r * maskWN r by exact_mod_cast this
  dsimp only [fee]
  split
  · have hp : 0<maskWN r := (by decide : 0<321940281).trans_le (maskWN_lower r hr)
    let c := maskA r*v (2*r%3^d) + maskB r*Pack.lifts d v ((2*r-1)/3%3^(d-1))
    have h := Nat.lt_mul_div_succ (c+maskWN r-1) hp
    rw [mul_add,mul_one,mul_comm (maskWN r)] at h
    change c ≤ (c + maskWN r-1)/maskWN r*maskWN r
    omega
  · rename_i hn
    have hb : maskB r=0 := by rw [maskB,ite_eq_right hn]
    have h := mask_sum r
    rw [hb,add_zero] at h
    rw [h,hb,zero_mul,add_zero,mul_comm]

theorem advance {d t : ℕ} {v : ℕ → ℕ} (hd : 6≤d) (h : Holds d t v) :
    Holds d (t+1) (fee d v) := by
  intro x hx
  let y := x%3^d
  have h0 : 65536*(2+score (move x false) t) ≤ (v (2*y%3^d):ℝ) := by
    have he := h _ (next_unit hx (Or.inl rfl : legal x false))
    simp only [move,Bool.false_eq_true,↓reduceIte] at he
    rw [show 2*y%3^d=2*x%3^d from Nat.mul_mod_mod _ _ _]
    exact he
  have h1 : maskLaw x true * (65536*(2+score (move x true) t)) ≤
      maskLaw x true * (Pack.lifts d v ((2*y-1)/3%3^(d-1)):ℝ) := by
    rcases (maskFair.nn x true).eq_or_lt with he|he
    · rw [←he,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ he.le
    have hm := Pack.lift_covers hd v (move x true)
    rw [Pack.move_mark hd hx] at hm
    exact (h _ (next_unit hx (maskFair.action x true he))).trans (Nat.cast_le.mpr hm)
  rw [score_step]
  have he := add_le_add (mul_le_mul_of_nonneg_left h0 (maskFair.nn x false)) h1
  have hb := pay d v y (Pack.unit_mod hd hx)
  have hdiv : 243 ∣ 3^d := pow_dvd_pow 3 (by omega : 5≤d)
  rw [show maskLaw y false=maskLaw x false from maskLaw_mod_of_dvd hdiv _ _,
    show maskLaw y true=maskLaw x true from maskLaw_mod_of_dvd hdiv _ _] at hb
  refine le_trans ?_ (he.trans hb)
  linarith only [maskFair.total x]

theorem persist {n t : ℕ} {u : ℝ} (hn : ∀ x, x%3≠0 → score x n ≤ u)
    (ht : n≤t) (x : ℕ) (hx : x%3≠0) : score x t ≤ u := by
  induction t, ht using Nat.le_induction generalizing x with
  | base => exact hn x hx
  | succ t ht ih =>
    have h1 (e : Bool) : maskLaw x e * score (move x e) t ≤ maskLaw x e * u := by
      rcases (maskFair.nn x e).eq_or_lt with he|hp
      · rw [←he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (ih _ (next_unit hx (maskFair.action _ _ hp))) hp.le
    rw [score_step]
    exact (add_le_add (h1 false) (h1 true)).trans_eq (by rw [←add_mul,maskFair.total,one_mul])

theorem entry_score {x : ℕ} (hx : x%243=146) (t : ℕ) :
    mean maskLaw x t (fun w => lg (maskW (walk x w)/maskW x)) = score x t := by
  have hw : maskW x=1209631512 := by
    rw [←maskW_mod x,hx,maskW,entry]
    norm_num
  rw [hw]
  rfl

#print axioms initial
#print axioms advance
#print axioms persist
#print axioms entry_score
end CollatzLocal.TritCube.Path.Fan.Tide.Gale.End
end
