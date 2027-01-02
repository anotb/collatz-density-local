module
public import FanTideMomentSeed
public import FanTidePackBounds
public import FanTideDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A directed estimate at any precision of at least six trits.
    Uniform estimates persist at every greater age. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
open Jet.High
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

theorem moment_succ (k t x : ℕ) :
    moment k (t+1) x =
      maskLaw x false * moment k t (move x false) +
      maskLaw x true * moment k t (move x true) := by
  simp only [moment,Function.iterate_succ_apply',Solo.step]

theorem directed_step (k t x : ℕ) (up : Bool) :
    directed up (moment k (t+1) x) =
      maskLaw x false * directed up (moment k t (move x false)) +
      maskLaw x true * directed up (moment k t (move x true)) := by
  rw [moment_succ]
  have h := maskFair.total x
  cases up <;> simp only [directed,orient,Bool.false_eq_true,↓reduceIte] <;>
    linarith only [congrArg (fun x : ℝ => (scale:ℝ)*x) h]

theorem initial_law (d k x : ℕ) (hd : 6≤d) (hx : x%3≠0) (up : Bool) :
    directed up (moment k 0 x) ≤ (logical d (params k up) 0 (x%3^d):ℝ) := by
  have h := seed_cost k (x%729) (by omega) up
  rw [maskLaw_mod_of_dvd (by decide : 243 ∣ 729),maskLaw_mod_of_dvd (by decide : 243 ∣ 729),
    B_mod729 _ _ hx,B_mod729 _ _ hx] at h
  rw [logical,Nat.mod_mod_of_dvd _ (show 729 ∣ 3^d from pow_dvd_pow 3 hd)]
  exact h

theorem unit_mod {d x : ℕ} (hd : 6≤d) (hx : x%3≠0) : (x%3^d)%3 ≠ 0 := by
  have h : 3 ∣ 3^d := dvd_pow_self 3 (by omega)
  rw [Nat.mod_mod_of_dvd _ h]
  exact hx

theorem move_mark {d x : ℕ} (hd : 6≤d) (hx : x%3≠0) :
    move x true%3^(d-1) = (2*(x%3^d)-1)/3%3^(d-1) := by
  have hu := unit_mod hd hx
  have hv : 1≤2*(x%3^d) := by omega
  have hw : 1≤2*x := by omega
  have he : 2*x-1 ≡ 2*(x%3^d)-1 [MOD 3^d] :=
    Nat.ModEq.sub hw hv ((Nat.mod_modEq _ _).symm.mul_left 2) Nat.ModEq.rfl
  have hh : 3 * 3^(d-1) = 3^d := by rw [←pow_succ',show d-1+1=d by omega]
  simp only [move,↓reduceIte]
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self (2*(x%3^d)-1),hh]
  exact congrArg (· / 3) (show (2*x-1)%3^d = (2*(x%3^d)-1)%3^d from he)

theorem lift_covers {d : ℕ} (hd : 6≤d) (f : ℕ → ℕ) (i : ℕ) :
    f (i%3^d) ≤ lifts d f (i%3^(d-1)) := by
  let m := 3^(d-1)
  have hm : 0<m := by unfold m; positivity
  have hn : 3^d=3*m := by unfold m; rw [←pow_succ',show d-1+1=d by omega]
  let j := i%3^d
  have hj : j<3*m := by rw [←hn];exact Nat.mod_lt _ (by positivity)
  have hq : j/m<3 := (Nat.div_lt_iff_lt_mul hm).2 hj
  have he : i%m + m*(j/m) = j := by
    have h := Nat.mod_add_div j m
    have hjm : j%m=i%m := Nat.mod_mod_of_dvd i (show m ∣ 3^d by rw [hn]; exact dvd_mul_left _ _)
    rw [hjm] at h
    exact h
  change f j ≤ max (f (i%m)) (max (f (m+i%m)) (f (2*m+i%m)))
  have hq0 : 0 ≤ j/m := Nat.zero_le _
  rcases (show j/m=0 ∨ j/m=1 ∨ j/m=2 by omega) with hv|hv|hv <;>
    rw [hv] at he
  · rw [show j=i%m by omega]; exact le_max_left _ _
  · rw [show j=m+i%m by omega]; exact le_max_of_le_right (le_max_left _ _)
  · rw [show j=2*m+i%m by omega]; exact le_max_of_le_right (le_max_right _ _)

theorem scalar_step (a b r : ℕ) (hr : r%3≠0) (ha : a≤6442450944) (hb : b≤6442450944) :
    maskLaw r false * a + maskLaw r true * b ≤
    ((if r%9 = 2 ∨ r%9 = 8 then numerator (share (r%243)) a b / 1073741824 else a : ℕ):ℝ) := by
  have hp : share (r%243) = share r := by rw [share,share,maskB_mod,maskWN_mod]
  rw [maskLaw_expect_le r hr,maskA_mod,maskB_mod,maskW,hp]
  suffices maskA r * a + maskB r * b ≤
      (if r%9=2 ∨ r%9=8 then numerator (share r) a b / 1073741824 else a) * maskWN r by
    exact_mod_cast this
  rw [mul_comm _ (maskWN r)]
  split
  · exact blend_majorant r a b ha hb
  · rename_i hk
    have hzero : maskB r=0 := by rw [maskB,ite_eq_right hk]
    have hs := mask_sum r
    rw [hzero,add_zero] at hs
    rw [hs,hzero,zero_mul,add_zero]

theorem logical_law {d t x : ℕ} (k : ℕ) (up : Bool) (hd : 6≤d) (ht : t≤96) (hx : x%3≠0) :
    directed up (moment k t x) ≤ (logical d (params k up) t (x%3^d):ℝ) := by
  induction t generalizing x with
  | zero => exact initial_law d k x hd hx up
  | succ t ih =>
    let f := logical d (params k up) t
    let y := x%3^d
    let u := f (2*y%3^d)
    let z := (2*y-1)/3%3^(d-1)
    let v := lifts d f z
    have hf (i : ℕ) : f i≤6442450944 := (logical_le d k up t i).trans (by omega)
    have hv : v≤6442450944 := max_le (hf _) (max_le (hf _) (hf _))
    rw [directed_step]
    have h0 : directed up (moment k t (move x false)) ≤ (u:ℝ) := by
      have he := ih (by omega) (next_unit hx (Or.inl rfl : legal x false))
      simp only [move,Bool.false_eq_true,↓reduceIte] at he
      dsimp only [u,y]
      rw [Nat.mul_mod_mod]
      exact he
    have h1 : maskLaw x true * directed up (moment k t (move x true)) ≤ maskLaw x true * v := by
      rcases (maskFair.nn x true).eq_or_lt with he|hp
      · rw [←he,zero_mul,zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      have he := ih (by omega) (next_unit hx (maskFair.action x true hp))
      have hm := lift_covers hd f (move x true)
      rw [move_mark hd hx] at hm
      exact he.trans (Nat.cast_le.mpr hm)
    refine (add_le_add (mul_le_mul_of_nonneg_left h0 (maskFair.nn x false)) h1).trans ?_
    have hvd : 243 ∣ 3^d := pow_dvd_pow 3 (by omega : 5≤d)
    rw [←maskLaw_mod_of_dvd hvd x false,←maskLaw_mod_of_dvd hvd x true,logical]
    exact scalar_step u v y (unit_mod hd hx) (hf _) hv

theorem moment_bound {d k t x u : ℕ} {up : Bool} (hd : 6≤d) (ht : t≤96) (hx : x%3≠0)
    (hc : logical d (params k up) t (x%3^d) ≤ u) :
    orient up (moment k t x) ≤ 2*(u:ℝ)/1073741824-1 := by
  have h := (logical_law k up hd ht hx).trans (Nat.cast_le.mpr hc)
  unfold directed scale at h
  push_cast at h
  linarith only [h]

theorem upper_persists {k j t : ℕ} {u : ℝ}
    (h : ∀ x, x%3≠0 → moment k j x ≤ u) (ht : j≤t) (x : ℕ) (hx : x%3≠0) :
    moment k t x ≤ u := by
  induction t, ht using Nat.le_induction generalizing x with
  | base => exact h x hx
  | succ t ht ih =>
    have h1 (e : Bool) : maskLaw x e * moment k t (move x e) ≤ maskLaw x e * u := by
      rcases (maskFair.nn x e).eq_or_lt with he|hp
      · rw [←he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (ih _ (next_unit hx (maskFair.action _ _ hp))) hp.le
    rw [moment_succ]
    exact (add_le_add (h1 false) (h1 true)).trans_eq (by rw [←add_mul,maskFair.total,one_mul])

theorem lower_persists {k j t : ℕ} {u : ℝ}
    (h : ∀ x, x%3≠0 → u ≤ moment k j x) (ht : j≤t) (x : ℕ) (hx : x%3≠0) :
    u ≤ moment k t x := by
  induction t, ht using Nat.le_induction generalizing x with
  | base => exact h x hx
  | succ t ht ih =>
    have h1 (e : Bool) : maskLaw x e * u ≤ maskLaw x e * moment k t (move x e) := by
      rcases (maskFair.nn x e).eq_or_lt with he|hp
      · rw [←he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (ih _ (next_unit hx (maskFair.action _ _ hp))) hp.le
    rw [moment_succ]
    refine le_trans ?_ (add_le_add (h1 false) (h1 true))
    rw [←add_mul,maskFair.total,one_mul]

#print axioms moment_bound
#print axioms lower_persists
#print axioms upper_persists
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
end
end
