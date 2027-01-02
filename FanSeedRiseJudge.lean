module
public import FanSeedRiseBook
public import FanSeedRiseTime
public import D37GatherFast

/-! Updating the dividend and the price uses one shared bit per position. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Batch PredictJet
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
variable {n k i : ℕ} {x c d : ℕ → ℕ}

theorem bump_le (k a : ℕ) : bump k a ≤ a := by
  have hp := Nat.two_pow_pos k
  have ht := Nat.le_mul_of_pos_right a hp
  apply Nat.le_of_lt_succ
  rw [bump,Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
  omega

theorem bump_vec (hk : k ≤ 22) (hx : ∀ j<n, x j < 2^62) :
    slice n (63-k) k (vec n x+(2^k-1)*repeatOnes n) = vec n (fun j => bump k (x j)) := by
  have big (j : ℕ) (hj : j<n) : x j + (2^k-1) < 2^63 := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
    have := hx j hj
    omega
  have hf : Fits n (fun j => x j+(2^k-1)) := fun j hj => (big _ hj).trans (by decide)
  rw [copies,vec_sum,slice_eq _ _ (by omega : k+(63-k) ≤ 64)]
  refine vec_congr fun j hj => ?_
  rw [digit_vec hf hj]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k),← pow_add,Nat.sub_add_cancel (by omega)]
  exact big j hj

theorem rebate_le (k v : ℕ) : loss k * v / 2^32 ≤ v := by
  have h : loss k ≤ 2^32 := Nat.sub_le _ _
  have ht := Nat.mul_le_mul_right v h
  exact (Nat.div_le_div_right ht).trans (le_of_eq (Nat.mul_div_cancel_left _ (by decide)))

theorem loss_vec (k : ℕ) (hc : ∀ j<n, c j < 2^30) :
    slice n 32 32 (loss k*vec n c) = vec n (fun j => loss k*c j/2^32) := by
  have hf : Fits n (fun j => loss k*c j) := by
    intro j hj
    have h : loss k ≤ 2^32 := Nat.sub_le _ _
    exact (Nat.mul_le_mul h (hc j hj).le).trans_lt (by decide)
  rw [vec_mul,slice_eq _ _ (by decide : 32+32 ≤ 64)]
  refine vec_congr fun j hj => ?_
  rw [digit_vec hf hj]
  exact Nat.mod_eq_of_lt ((rebate_le _ _).trans_lt ((hc j hj).trans (by decide)))

theorem run_vec (hi : i ≤ 23) (hd : ∀ j<n, d j < 2^62)
    (hx : ∀ j<n, x j ≤ d j) (hc : ∀ j<n, c j < 2^30) :
    upper n (vec n d) i (vec n x) (vec n c) =
      vec n (fun j => scalar (d j) i (x j) (c j)) := by
  induction i generalizing x c with
  | zero => simp only [upper,scalar]
  | succ i ih =>
    let k := 22-i
    let v := fun j => bump k (x j)
    let l := fun j => loss k * c j/2^32
    let w := fun j => if x j + v j ≤ d j then 1 else 0
    let y := fun j => x j + v j*w j
    let a := fun j => c j - l j*w j
    have hv (j : ℕ) (hj : j<n) : x j < 2^62 := (hx _ hj).trans_lt (hd _ hj)
    have hw (j : ℕ) (_ : j<n) : w j ≤ 1 := by unfold w; split <;> decide
    have hk (j : ℕ) (hj : j<n) : x j+v j < high := by
      have := hv j hj
      have h1 : v j ≤ x j := bump_le _ _
      unfold high
      omega
    have hb : flags n (vec n d) (vec n (fun j => x j+v j)) = vec n w :=
      flags_eq (fun j hj => (hd j hj).trans (by decide)) hk
    have hℓ (j : ℕ) (hj : j<n) : l j*w j ≤ c j := by
      have hh := Nat.mul_le_mul_left (l j) (hw j hj)
      rw [Nat.mul_one] at hh
      exact hh.trans (rebate_le _ _)
    have ht : Fits n v := fun j hj =>
      (bump_le _ _).trans_lt ((hv _ hj).trans (by decide))
    have hl : Fits n l := fun j hj =>
      (rebate_le _ _).trans_lt ((hc _ hj).trans (by decide))
    have hy (j : ℕ) (hj : j<n) : y j ≤ d j := by
      unfold y w
      split <;> simp only [mul_one,mul_zero,add_zero]
      · assumption
      exact hx _ hj
    have ha (j : ℕ) (hj : j<n) : a j < 2^30 :=
      (Nat.sub_le _ _).trans_lt (hc _ hj)
    simp only [upper,bump_vec (show 22-i ≤ 22 by omega) hv,loss_vec _ hc,vec_sum]
    rw [hb, Nat.and_comm ((base-1)*vec n w),Nat.and_comm ((base-1)*vec n w)]
    change upper n _ i (vec n x + select (vec n v) (vec n w))
      (vec n c - select (vec n l) (vec n w)) = _
    rw [select_eq ht hw,select_eq hl hw,vec_sum,vec_diff hℓ,
      ih (x:=y) (c:=a) (by omega) hy ha]
    refine vec_congr fun j hj => ?_
    simp only [y,a,w,v,l,k,scalar,down]
    split <;> simp

theorem scalar_le (i x d c : ℕ) : scalar d i x c ≤ c := by
  induction i generalizing x c with
  | zero => exact le_rfl
  | succ i ih =>
    rw [scalar]
    split
    · exact (ih _ _).trans (Nat.sub_le _ _)
    exact ih _ _

#print axioms run_vec
#print axioms scalar_le
end CollatzLocal.Frugal.Rise.Gain
end

/-! The price is an upper bound for the sixteenth power even when some
binary updates are skipped. All estimates are on natural numbers. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile (R up ceilDiv)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 5000

namespace Law

theorem ceil_up (a b : ℕ) (hb : 0 < b) : a ≤ (1+a/b)*b := by
  have h := Nat.mod_add_div a b
  have h' := Nat.mod_lt a hb
  rw [Nat.mul_comm] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem step_size (k y : ℕ) : (2^k+1)*y ≤ 2^k*(y+bump k y) := by
  have ht := Nat.mod_lt (y+(2^k-1)) (by positivity : 0 < 2^k)
  have hm := Nat.mod_add_div (y+(2^k-1)) (2^k)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
  unfold bump
  omega

theorem discount (k : ℕ) :
    (2^k)^16 * 2^32 ≤ (2^32 - loss k) * (2^k+1)^16 := by
  have hh := ceil_up ((2^k)^16 * 2^32) ((2^k+1)^16) (by positivity)
  rw [loss]
  by_cases h : 1 + (2^k)^16 * 2^32 / (2^k+1)^16 ≤ 2^32
  · rw [Nat.sub_sub_self h]
    exact hh
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), Nat.sub_zero,
        Nat.mul_comm (2^32)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) 16)

theorem paid (k c : ℕ) : (2^32 - loss k)*c ≤ down k c * 2^32 := by
  rw [down,Nat.sub_mul,Nat.sub_mul,Nat.mul_comm c]
  exact Nat.sub_le_sub_left (Nat.div_mul_le_self _ _) _

theorem price_step (k c : ℕ) : c * (2^k)^16 ≤ down k c * (2^k+1)^16 := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^32)
  calc
    _ = c * ((2^k)^16 * 2^32) := Nat.mul_assoc _ _ _
    _ ≤ c * ((2^32 - loss k) * (2^k+1)^16) := Nat.mul_le_mul_left _ (discount k)
    _ = (2^32 - loss k)*c * (2^k+1)^16 := by ac_rfl
    _ ≤ down k c * 2^32 * (2^k+1)^16 := Nat.mul_le_mul_right _ (paid k c)
    _ = _ := by ac_rfl

theorem potential (k c y : ℕ) : c * y^16 ≤ down k c * (y+bump k y)^16 := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2^k)^16)
  calc
    _ = c * (2^k)^16 * y^16 := by ac_rfl
    _ ≤ down k c * (2^k+1)^16 * y^16 := Nat.mul_le_mul_right _ (price_step k c)
    _ = down k c * ((2^k+1)*y)^16 := by rw [mul_pow,Nat.mul_assoc]
    _ ≤ down k c * (2^k*(y+bump k y))^16 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (step_size k y) 16)
    _ = _ := by rw [mul_pow]; ac_rfl

/-- Every branch preserves the upper barrier. In the result we immediately
enlarge the last y to the barrier, so the recursion needs no extra output. -/
theorem carry (den i y c : ℕ) (hy : y ≤ den) :
    c * y^16 ≤ scalar den i y c * den^16 := by
  induction i generalizing y c with
  | zero =>
    rw [scalar]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 16)
  | succ i ih =>
    rw [scalar]
    split
    · rename_i h
      exact (potential _ c y).trans (ih _ _ h)
    · exact ih _ _ hy

theorem power {x d : ℕ} (hd : 0 < d) (hx : x+d-1 ≤ upperBase*d) :
    (ceilDiv x d)^16 ≤ cost x d * R^15 := by
  have hu : upperBase^16 ≤ upperCost * R^15 :=
    ceil_up _ _ (by decide +kernel : 0 < R^15)
  have hl : ceilDiv x d * d ≤ x+d-1 := Nat.div_mul_le_self _ _
  have hi := carry (upperBase*d) 23 (x+d-1) upperCost hx
  apply Nat.le_of_mul_le_mul_right _ (by
    have hp : 0 < upperBase := by decide
    exact Nat.pow_pos (Nat.mul_pos hp hd) : 0 < (upperBase*d)^16)
  calc
    _ = upperBase^16 * (ceilDiv x d * d)^16 := by rw [mul_pow,mul_pow,Nat.mul_left_comm]
    _ ≤ (upperCost * R^15) * (x+d-1)^16 := Nat.mul_le_mul hu (Nat.pow_le_pow_left hl 16)
    _ = upperCost * (x+d-1)^16 * R^15 := by ac_rfl
    _ ≤ cost x d * (upperBase*d)^16 * R^15 := Nat.mul_le_mul_right _ hi
    _ = _ := by ac_rfl

theorem finish {z c : ℕ} (hv : z^16 ≤ c*R^15) (hc : c ≤ 3*R) :
    up z 16 ≤ c+45 := by
  have hz : 64*z ≤ 69*R := by
    have hm : z^16 ≤ 289406976^16 :=
      hv.trans ((Nat.mul_le_mul_right _ hc).trans (by decide +kernel))
    have ht := (Nat.pow_le_pow_iff_left (by decide : (16:ℕ) ≠ 0)).mp hm
    unfold R
    omega
  have h := roundup hz 16
  rw [fee16] at h
  apply Nat.le_of_mul_le_mul_right _ (by decide +kernel : 0 < R^16)
  calc
    _ ≤ R*z^16 + 45*R^16 := h
    _ ≤ R*(c*R^15) + 45*R^16 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _
    _ = _ := by ring

end Law

theorem cost_ok {x d : ℕ} (hd : 0 < d) (hx : x+d-1 ≤ upperBase*d)
    (h : cost x d ≤ 3*R) : up (ceilDiv x d) 16 ≤ cost x d + 45 :=
  Law.finish (Law.power hd hx) h

#print axioms Law.potential
#print axioms Law.carry
#print axioms Law.power
#print axioms cost_ok

end CollatzLocal.Frugal.Rise.Gain
end

/-! One packed upper bound gives all three scalar pressure comparisons. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile (R up ceilDiv)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 5000
variable {n b : ℕ} {u d e f : ℕ → ℕ}

theorem price_lane (hp : ∀ j<n, 2 ≤ u j) (hu : ∀ j<n, u j < 2^61)
    (hd : ∀ j<n, d j < 2^33)
    (hh : leAll n (vec n u + vec n d - repeatOnes n) (upperBase*vec n d) = true) :
    ∃ a : ℕ → ℕ, test n (vec n u) (vec n d) = vec n a ∧
      ∀ j<n, 0 < d j ∧ a j ≤ 2^32 ∧
        (a j ≤ 3*R → up (ceilDiv (u j) (d j)) 16 ≤ a j + 45) := by
  let den := fun j => upperBase * d j
  let x := fun j => u j + d j - 1
  have hden (j : ℕ) (hj : j<n) : den j < 2^62 := by
    have := hd j hj
    unfold den upperBase
    omega
  have hx (j : ℕ) (hj : j<n) : x j < high := by
    have := hd j hj
    have := hu j hj
    unfold x high
    omega
  have hp' (j : ℕ) (hj : j<n) : 1 ≤ u j + d j := by have := hp j hj; omega
  rw [vec_sum,ones,vec_diff hp',vec_mul] at hh
  have hle : ∀ j<n, x j ≤ den j :=
    leAll_spec hx (fun j hj => (hden j hj).trans (by decide)) hh
  refine ⟨fun j => cost (u j) (d j),?_,?_⟩
  · rw [test,vec_mul,vec_sum,ones,vec_diff hp',vec_mul]
    exact run_vec (by decide) hden hle (fun _ _ => initial)
  intro j hj
  have hv := hle j hj
  have h₀ : 0 < d j := by
    have := hp j hj
    unfold x den upperBase at hv
    omega
  exact ⟨h₀,(scalar_le ..).trans (initial.le.trans (by decide)),cost_ok h₀ hv⟩

theorem judge_eq (hp : ∀ j<n, 2 ≤ u j) (hu : ∀ j<n, u j < 2^61)
    (hd : ∀ j<n, d j < 2^33) (he : ∀ j<n, e j < 2^33)
    (hf : ∀ j<n, f j < 2^33) (hb : b ≤ 3*R)
    (h : judge n b (vec n u) (vec n d) (vec n e) (vec n f) = true) :
    ∀ j<n, 0 < d j ∧ 0 < e j ∧ 0 < f j ∧ up (ceilDiv (u j) (d j)) 16 +
       up (ceilDiv (u j) (e j)) 16 + up (ceilDiv (u j) (f j)) 16 ≤ b := by
  simp only [judge,Bool.and_eq_true] at h
  obtain ⟨a,ha,aa⟩ := price_lane hp hu hd h.1.1.1
  obtain ⟨c,hc,cc⟩ := price_lane hp hu he h.1.1.2
  obtain ⟨g,hg,gg⟩ := price_lane hp hu hf h.1.2
  have hh := h.2
  rw [ha,hc,hg,copies,copies,vec_sum,vec_sum,vec_sum] at hh
  have hl (j : ℕ) (hj : j<n) : a j + c j + g j + 135 < high := by
    have := (aa j hj).2.1
    have := (cc j hj).2.1
    have := (gg j hj).2.1
    unfold high
    omega
  intro j hj
  have h₀ := leAll_spec hl (g:=fun _ => b)
      (fun _ _ => hb.trans_lt (by decide +kernel)) hh j hj
  change a j+c j+g j+135 ≤ b at h₀
  obtain ⟨ap,_,a₁⟩ := aa j hj
  obtain ⟨cp,_,c₁⟩ := cc j hj
  obtain ⟨gp,_,g₁⟩ := gg j hj
  exact ⟨ap,cp,gp,by
    have := a₁ (by omega)
    have := c₁ (by omega)
    have := g₁ (by omega)
    omega⟩

#print axioms price_lane
#print axioms judge_eq
end CollatzLocal.Frugal.Rise.Gain
end

/-! Each step checks the price simultaneously on 2187 addresses. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Pages (line line_mod)
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4000000

variable {n : ℕ} {v W : ℕ → ℕ}

theorem limit33 (hf : Fits n v) (hc : caps n 33 (vec n v) = true) :
    ∀ j<n, v j < 2^33 := by
  have e : vec n v &&& ((2^33-1)*repeatOnes n) = vec n v := beq_iff_eq.mp hc
  rw [copies] at e
  intro j hj
  have h := congrArg (fun x => digit x j) e
  rw [digit_mask,digit_vec hf hj,digit_vec (const_fits (by decide : 2^33-1 < base)) hj] at h
  have h' : v j &&& (2^33-1) ≤ 2^33-1 := Nat.and_le_right
  rw [h] at h'
  exact h'.trans_lt (by decide)


theorem suitable : Suitable rule := by constructor <;> decide +kernel
variable (p : Pages rule stride W)
include p

theorem test_eq (x t : ℕ)
    (h : rowCheck W x (vec N (fun j => den rule (expand stride W) (20+t) (line stride x j))) = true)
    (hu : x%3 ≠ 0) :
    ∀ j<K, row rule (expand stride W) (line stride x j) = true := by
  let D := fun j => den rule (expand stride W) (20+t) (line stride x j)
  let d := fun j => D j - 1
  let u := fun j => raw rule (expand stride W) (x+stride*(3*j))
  have hv (j : ℕ) : (line stride x j)%3 ≠ 0 := by rw [line_mod]; exact hu
  have he (j : ℕ) : u j = raw rule (expand stride W) (line stride x j) := by
    rw [show line stride x j=x+stride*(3*j) by unfold line; ring]
  have hf : Fits N u := fun j _ => by
    rw [he]
    exact ((raw_bound p.suit p.all (hv j)).2.trans p.suit.cap).trans_lt (by decide)
  have hd (j : ℕ) : D j < 2^34 := den_cap p.suit p.all _ _
  have h₀ (j : ℕ) (_ : j<N) : D j < high := (hd j).trans (by decide)
  simp only [rowCheck,Bool.or_eq_true,beq_iff_eq,hu,false_or,Bool.and_eq_true] at h
  have hp := h.1.1
  rw [ones] at hp
  have hl := leAll_spec (f:=fun _ => 1) (fun _ _ => by decide) h₀ hp
  have h₁ : Fits N d := fun j _ => ((Nat.sub_le ..).trans_lt (hd j)).trans (by decide)
  have ht := h.2
  rw [p.raw_vec hu (by decide) (by decide),band_vec hf (by decide),vec_mul,
    ones,vec_diff hl,band_vec h₁ (by decide),band_vec h₁ (by decide),band_vec h₁ (by decide)] at ht
  let v := fun j => rule.L*u (0*K+j)
  have hf' (j : ℕ) : 2 ≤ v j ∧ v j < 2^61 := by
    unfold v
    rw [he]
    have hg := raw_bound p.suit p.all (hv (0*K+j))
    exact ⟨(by decide +kernel : 2 ≤ rule.L * rule.vf).trans
      (Nat.mul_le_mul_left _ hg.1),
      (Nat.mul_le_mul_left _ hg.2).trans_lt (by decide +kernel)⟩
  have hmax : ∀ j<N, D j < 2^33 :=
    limit33 (v:=D) (fun j _ => (hd _).trans (by decide)) h.1.2
  have h₂ (a : ℕ) (ha : a < 3) (j : ℕ) (hj : j<K) : d (a*K+j) < 2^33 := by
    refine (Nat.sub_le ..).trans_lt (hmax _ ?_)
    unfold N K at *
    omega
  intro j hj
  have h₃ := judge_eq (fun j _ => (hf' j).1) (fun j _ => (hf' j).2)
    (h₂ 0 (by decide)) (h₂ 1 (by decide)) (h₂ 2 (by decide)) p.suit.peak ht j hj
  have hj' (a : ℕ) : d (a*K+j) ≤ den rule (expand stride W) 20 (line stride x j+a*rule.n) := by
    have h' : line stride x j+a*rule.n = line stride x (a*K+j) := by
      rw [p.stride]
      unfold N line K
      ring
    rw [h']
    exact reduced_le p.suit p.all _ _
  simp only [v,zero_mul,zero_add,he] at h₃
  have h₄ := hj' 0
  have h₅ := hj' 1
  simp only [zero_mul,zero_add,add_zero] at h₄
  rw [one_mul rule.n] at h₅
  exact row_ok p.suit p.all (hv j) h₄ h₅ (hj' 2) h₃

theorem walk (t x : ℕ) :
    (pass W t x).1 =
      vec N (fun j => den rule (expand stride W) (19+t) (line stride x j)) := by
  induction t generalizing x with
  | zero => rw [pass];exact p.pre_eq _ _
  | succ t ih =>
    rw [pass]
    dsimp only
    rw [ih,p.advance,Nat.add_assoc 19 t 1]

theorem covers (t x : ℕ) (h : (pass W t x).2 = true) :
    ∀ i<t, ∀ j<K, let y := (jump stride)^[i] x
    y%3 ≠ 0 → row rule (expand stride W) (line stride y j) = true := by
  induction t generalizing x with
  | zero => intro i hi;omega
  | succ t ih =>
    rw [pass] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    intro i hi j hj
    cases i with
    | zero =>
      have h₀ := h.2
      rw [walk p,p.advance,show 19+t+1=20+t by omega] at h₀
      exact fun h' => test_eq p x t h₀ h' j hj
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih (jump stride x) h.1 i (by omega) j hj


theorem segment (t x : ℕ) (h : (pass W t x).2 = true) : Section rule stride W x t :=
  covers p t x h

#print axioms suitable
#print axioms segment
end CollatzLocal.Frugal.Rise.Gain
end

/-! A single set of 23 binary price updates can cover many consecutive columns.
The raw values and the three lower denominators stay at matching positions. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain.Stack
open Batch PredictJet Finset
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile (up ceilDiv)
set_option maxHeartbeats 4100000
set_option maxRecDepth 17000
set_option exponentiation.threshold 1000000
variable {n m : ℕ} {P Q : Prop} {r : BatchState} {u d e f : ℕ}

structure Safe (x y z w : ℕ) : Prop where
  pos : 2 ≤ x
  small : x < 2^61
  a : y < 2^33
  b : z < 2^33
  c : w < 2^33

def Paid (x y z w : ℕ) : Prop :=
  0 < y ∧ 0 < z ∧ 0 < w ∧ up (ceilDiv x y) 16 +
    up (ceilDiv x z) 16 + up (ceilDiv x w) 16 ≤ rule.peak

def Bill (n u d e f : ℕ) (P : Prop) : Prop :=
  ∃ a b c h : ℕ → ℕ, u = vec n a ∧ d = vec n b ∧ e = vec n c ∧ f = vec n h ∧
    (∀ i<n, Safe (a i) (b i) (c i) (h i)) ∧
    ((∀ i<n, Paid (a i) (b i) (c i) (h i)) → P)

theorem empty (hp : P) : Bill 0 0 0 0 0 P := by
  exact ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,rfl,rfl,rfl,rfl,
    fun i hi => False.elim (Nat.not_lt_zero i hi),fun _ => hp⟩

theorem use_bill (h : Bill n u d e f P)
    (test : judge n rule.peak u d e f = true) : P := by
  obtain ⟨a,b,c,t,rfl,rfl,rfl,rfl,H,L⟩ := h
  exact L (judge_eq (fun j hj => (H j hj).pos) (fun j hj => (H j hj).small)
    (fun j hj => (H j hj).a) (fun j hj => (H j hj).b) (fun j hj => (H j hj).c)
    (by decide +kernel) test)

variable {k : ℕ}

def pushAt (k h j : ℕ) := h + (j <<< (64*k))

def addVec (k : ℕ) (a b : ℕ → ℕ) (i : ℕ) := if i < k then a i else b (i-k)

theorem pushAt_vec (a b : ℕ → ℕ) :
    pushAt k (vec k a) (vec n b) = vec (k+n) (addVec k a b) := by
  have hh : 2^(64*k) = base^k := by rw [base_two,← pow_mul]
  rw [pushAt,Nat.shiftLeft_eq,hh,mul_comm (vec n b)]
  unfold vec
  rw [sum_range_add,mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [addVec,ite_eq_left (mem_range.mp hi)]
  · exact sum_congr rfl fun i _ => by
      rw [addVec,ite_eq_right (by omega : ¬k+i < k),Nat.add_sub_cancel_left,pow_add,mul_assoc]

theorem prependAt {a b c h : ℕ} (left : Bill k a b c h P) (right : Bill n u d e f Q) :
    Bill (k+n) (pushAt k a u) (pushAt k b d) (pushAt k c e) (pushAt k h f) (P ∧ Q) := by
  obtain ⟨x,y,z,t,rfl,rfl,rfl,rfl,H,L⟩ := left
  obtain ⟨x',y',z',t',rfl,rfl,rfl,rfl,H',L'⟩ := right
  refine ⟨addVec k x x',addVec k y y',addVec k z z',addVec k t t',
    pushAt_vec ..,pushAt_vec ..,pushAt_vec ..,pushAt_vec ..,?_,?_⟩
  · intro i hi
    by_cases hs : i < k
    · simpa only [addVec,ite_eq_left hs] using H i hs
    simpa only [addVec,ite_eq_right hs] using H' (i-k) (by omega)
  intro f
  constructor
  · apply L
    intro i hi
    simpa only [addVec,ite_eq_left hi] using f i (by omega)
  · apply L'
    intro i hi
    simpa only [addVec,ite_eq_right (by omega : ¬ k+i<k),Nat.add_sub_cancel_left]
      using f (k+i) (by omega)

theorem push_vec (a b : ℕ → ℕ) :
    push (vec K a) (vec n b) = vec (K+n) (addVec K a b) :=
  pushAt_vec (n:=n) (k:=K) a b

theorem prepend {a b c h : ℕ} (left : Bill K a b c h P) (right : Bill n u d e f Q) :
    Bill (K+n) (push a u) (push b d) (push c e) (push h f) (P ∧ Q) :=
  prependAt left right

theorem Bill.mono (h : Bill n u d e f P) (hp : P → Q) : Bill n u d e f Q := by
  obtain ⟨a,b,c,t,ha,hb,hc,ht,H,L⟩ := h
  exact ⟨a,b,c,t,ha,hb,hc,ht,H,hp ∘ L⟩

#print axioms use_bill
#print axioms prepend
end CollatzLocal.Frugal.Rise.Gain.Stack
end

/-! The packed invoice keeps the full end page for the next step. A successful
invoice pays for every tested column, including all three comparison bands. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain.Stack
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Pages (line line_mod)
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4000000

variable {W : ℕ → ℕ} {t x : ℕ}

def sheet (W : ℕ → ℕ) (t x : ℕ) :=
  vec N (fun j => den rule (expand stride W) t (line stride x j))

def Covered (W : ℕ → ℕ) (x : ℕ) :=
  ∀ j<K, row rule (expand stride W) (line stride x j) = true

def Account (W : ℕ → ℕ) (t x : ℕ) (r : BatchState) :=
  r.endPage = sheet W (19+t) x ∧
    (r.ok = true → Bill r.length r.u r.d r.e r.f (Section rule stride W x t))

theorem extend (hs : Section rule stride W (jump stride x) t)
    (hx : x%3 ≠ 0 → Covered W x) : Section rule stride W x (t+1) := by
  intro i hi j hj
  cases i with
  | zero => exact fun h => hx h j hj
  | succ i =>
    rw [Function.iterate_succ_apply]
    exact hs i (by omega) j hj

section
variable (p : Pages rule stride W)
include p

theorem page_lt (hx : x%3 ≠ 0) : W (x%stride)<base^N :=
  (size_eq p.suit p.range (p.within _ (Nat.mod_lt x p.pos) (p.units hx))).1

theorem fetch_eq (hx : x%3 ≠ 0) (ht : 0<t) (hu : t≤4) :
    fetch W x t = get stride W x t := by
  rw [fetch,get,Gather.Fast.pull_eq (page_lt p hx) ht hu]

theorem get_lt (hx : x%3 ≠ 0) (ht : 0<t) (hu : t≤4) :
    get stride W x t < base^N := by
  rw [get,pull_spec (page_lt p hx) ht hu]
  exact vec_lt (fun _ _ => digit_lt _ N _ (Nat.mod_lt _ (by decide)))

theorem take_eq (x : ℕ) (ht : 0<t) (hu : t≤4) :
    take W x t = read rule stride W x t := by
  rw [take,read]
  split
  next hx =>
    have ha : (4*x+1)%3 ≠ 0 := by omega
    rw [fetch_eq p ha (by decide) (by decide),
      Gather.Fast.pull_eq (get_lt p ha (by decide) (by decide)) ht hu]
  next hx => exact fetch_eq p hx ht hu

theorem value_eq (x : ℕ) : value W x = num rule stride W x := by
  rw [value,num,take_eq p _ (by decide) (by decide),take_eq p _ (by decide) (by decide)]

theorem step_eq (t x : ℕ) :
    step W x (sheet W t (jump stride x)) = sheet W (t+1) x := by
  have hl : sheet W t (jump stride x) < base^N :=
    vec_lt (fun _ _ => (den_cap p.suit p.all _ _).trans (by decide))
  rw [step,value_eq p,Gather.Fast.pull_eq hl (by decide) (by decide)]
  exact p.advance t x

theorem baseLine_eq (t x : ℕ) : baseLine W t x = sheet W t x := by
  induction t generalizing x with
  | zero => simp only [baseLine,sheet,den,vec_zero]
  | succ t ih => rw [baseLine,ih,step_eq p]

theorem pullK_eq (hx : x%3 ≠ 0) :
    Gather.Fast.pullK (x/stride) (W (x%stride)) =
    vec K (fun j => raw rule (expand stride W) (x+stride*(3*j))) := by
  rw [← vec_digit (page_lt p hx),Gather.Fast.pullK_vec (digit_lt _ N)]
  exact vec_congr fun j _ => (p.read_raw x (3*j)).symm

theorem column (x t : ℕ) (hu : x%3 ≠ 0)
    (hp : leAll N (repeatOnes N) (sheet W (20+t) x) = true)
    (hc : caps N 33 (sheet W (20+t) x) = true) :
    let d := sheet W (20+t) x - repeatOnes N
    Bill K (rule.L * Gather.Fast.pullK (x/stride) (W (x%stride)))
      (band d 0) (band d 1) (band d 2) (Covered W x) := by
  let D := fun j => den rule (expand stride W) (20+t) (line stride x j)
  let d := fun j => D j - 1
  let u := fun j => raw rule (expand stride W) (x+stride*(3*j))
  let v := fun j => rule.L*u j
  have hv (j : ℕ) : (line stride x j)%3 ≠ 0 := by rw [line_mod]; exact hu
  have he (j : ℕ) : u j = raw rule (expand stride W) (line stride x j) := by
    rw [show line stride x j=x+stride*(3*j) by unfold line; ring]
  have hd (j : ℕ) : D j < 2^34 := den_cap p.suit p.all _ _
  have h₀ (j : ℕ) (_ : j<N) : D j < high := (hd j).trans (by decide)
  rw [ones] at hp
  have hl := leAll_spec (f:=fun _ => 1) (fun _ _ => by decide) h₀ hp
  have h₁ : Fits N d := fun j _ => ((Nat.sub_le ..).trans_lt (hd j)).trans (by decide)
  have hf (j : ℕ) : 2 ≤ v j ∧ v j < 2^61 := by
    unfold v
    rw [he]
    have hg := raw_bound p.suit p.all (hv j)
    exact ⟨(by decide +kernel : 2 ≤ rule.L * rule.vf).trans
      (Nat.mul_le_mul_left _ hg.1),
      (Nat.mul_le_mul_left _ hg.2).trans_lt (by decide +kernel)⟩
  have hmax : ∀ j<N, D j < 2^33 :=
    limit33 (v:=D) (fun j _ => (hd _).trans (by decide)) hc
  have h₂ (a : ℕ) (ha : a < 3) (j : ℕ) (hj : j<K) : d (a*K+j) < 2^33 := by
    refine (Nat.sub_le ..).trans_lt (hmax _ ?_)
    unfold K at hj
    unfold N K
    omega
  dsimp only [sheet]
  rw [pullK_eq p hu,vec_mul,ones,vec_diff hl,
    band_vec h₁ (by decide),band_vec h₁ (by decide),band_vec h₁ (by decide)]
  refine ⟨v,fun j => d (0*K+j),fun j => d (1*K+j),fun j => d (2*K+j),rfl,rfl,rfl,rfl,?_,?_⟩
  · intro j hj
    exact ⟨(hf j).1,(hf j).2,h₂ 0 (by decide) j hj,h₂ 1 (by decide) j hj,h₂ 2 (by decide) j hj⟩
  intro h j hj
  have h₃ := h j hj
  have hj' (a : ℕ) : d (a*K+j) ≤ den rule (expand stride W) 20 (line stride x j+a*rule.n) := by
    have h' : line stride x j+a*rule.n = line stride x (a*K+j) := by
      rw [p.stride]
      unfold N line K
      ring
    rw [h']
    exact reduced_le p.suit p.all _ _
  simp only [Paid,v,zero_mul,zero_add,he] at h₃
  have h₄ := hj' 0
  have h₅ := hj' 1
  simp only [zero_mul,zero_add,add_zero] at h₄
  rw [one_mul rule.n] at h₅
  exact row_ok p.suit p.all (hv j) h₄ h₅ (hj' 2) h₃

theorem add_account {r : BatchState} (hs : Account W t (jump stride x) r) :
    Account W (t+1) x (add W x r) := by
  have he : step W x r.endPage = sheet W (20+t) x := by
    rw [hs.1,step_eq p,show 19+t+1=20+t by omega]
  dsimp only [add]
  rw [he]
  split
  next hx =>
    refine ⟨?_,?_⟩
    · rw [show 19+(t+1)=20+t by omega]
    · intro hr
      exact (hs.2 hr).mono fun h => extend h (fun hu => False.elim (hu hx))
  next hx =>
    refine ⟨?_,?_⟩
    · rw [show 19+(t+1)=20+t by omega]
    · intro hr
      simp only [Bool.and_eq_true] at hr
      exact (prepend (column p x t hx hr.1.2 hr.2) (hs.2 hr.1.1)).mono
        fun h => extend h.2 (fun _ => h.1)

theorem accounts (t x : ℕ) :
    Account W t x (rows W (baseLine W 19 (advance t x)) t x) := by
  induction t generalizing x with
  | zero =>
    rw [advance,rows,baseLine_eq p]
    exact ⟨rfl,fun _ => empty (fun i hi => False.elim (Nat.not_lt_zero i hi))⟩
  | succ t ih =>
    rw [advance,rows]
    exact add_account p (ih _)
end

theorem paid {W : ℕ → ℕ} {t x : ℕ} (hp : Pages rule stride W) (ht : invoice W t x = true) :
    Section rule stride W x t := by
  rw [invoice,verify,Bool.and_eq_true] at ht
  exact use_bill ((accounts hp t x).2 ht.1) ht.2

#print axioms column
#print axioms paid
end CollatzLocal.Frugal.Rise.Gain.Stack
end

