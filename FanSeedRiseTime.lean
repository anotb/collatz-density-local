module
public import D37FrugalJudge
public import D37ProfilePeriodic
public import D37DyadMask
public import D37FrugalOrbitRaw
public import D37OriginOrbit

/-! A long sweep may replace all 20-step recursions. From any initial
tail below 2^34, one subtraction at the tested position suffices. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 6500

structure Suitable (c : Config) : Prop where
  pos : 0 < c.n
  ternary : c.n % 3 = 0
  lower : 0 < c.vf
  larger : 0 < c.vmax
  cap : c.vmax ≤ 2^32
  low : 0 < c.L
  price : c.L ≤ 2^29
  a : c.a ≤ 74358792
  b : c.b ≤ 2^29
  g : c.g ≤ 2^29
  peak : c.peak ≤ 3*R

theorem fit_primary : Suitable primary := by constructor <;> decide +kernel
theorem fit_second : Suitable second := by constructor <;> decide +kernel
theorem fit_third : Suitable third := by constructor <;> decide +kernel

def Bounded (c : Config) (T : ℕ → ℕ) : Prop :=
  ∀ z < c.n, z%3 ≠ 0 → c.vf ≤ T z ∧ T z ≤ c.vmax

def influence : ℕ → ℕ
  | 0 => 2^34-1
  | n+1 => (74358792 * influence n + R-1)/R

theorem tail_error : influence 20 = 1 := by decide +kernel

variable {c : Config} {T : ℕ → ℕ} {x m : ℕ}

theorem raw_bound (hs : Suitable c) (hb : Bounded c T) (hu : x%3 ≠ 0) :
    c.vf ≤ raw c T x ∧ raw c T x ≤ c.vmax := by
  exact hb _ (Nat.mod_lt _ hs.pos) (by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hs.ternary)]
    exact hu)

theorem read_cap (hs : Suitable c) (hb : Bounded c T) (x : ℕ) :
    readLower c T x ≤ 2^32 := by
  rw [readLower]
  split
  next h =>
    have hx : (4*x+1)%3 ≠ 0 := by omega
    have hm := Nat.mul_le_mul hs.a ((raw_bound hs hb hx).2.trans hs.cap)
    exact (Nat.div_le_div_right hm).trans (by decide +kernel)
  next h => exact (raw_bound hs hb h).2.trans hs.cap

theorem numerator_cap (hs : Suitable c) (hb : Bounded c T) (x : ℕ) :
    numerator c T x ≤ 2^61 := by
  rw [numerator]
  split
  · exact (Nat.mul_le_mul hs.g (read_cap hs hb _)).trans_eq (by decide)
  split
  · exact (Nat.mul_le_mul hs.b (read_cap hs hb _)).trans_eq (by decide)
  exact Nat.zero_le _

theorem den_cap (hs : Suitable c) (hb : Bounded c T) (m x : ℕ) :
    den c T m x < 2^34 := by
  induction m generalizing x with
  | zero => rw [den]; decide
  | succ m ih =>
    rw [den]
    have ht := Nat.mul_le_mul hs.a (ih (4*x+1)).le
    have hh := Nat.add_le_add (numerator_cap hs hb x) ht
    exact (Nat.div_le_div_right hh).trans_lt (by decide +kernel)

theorem bounded_price (hs : Suitable c) (hb : Bounded c T) (hu : x%3 ≠ 0) :
    1 ≤ c.L * raw c T x ∧ c.L * raw c T x < Batch.high := by
  have hv := raw_bound hs hb hu
  exact ⟨Nat.mul_pos hs.low (hs.lower.trans_le hv.1),
    (Nat.mul_le_mul hs.price (hv.2.trans hs.cap)).trans_lt (by decide)⟩

theorem influence_bound (hs : Suitable c) (hb : Bounded c T) (n m x : ℕ) :
    den c T (n+m) x ≤ den c T n x + influence n := by
  induction n generalizing x with
  | zero =>
    rw [zero_add,den,zero_add,influence]
    exact Nat.le_sub_one_of_lt (den_cap hs hb _ _)
  | succ n ih =>
    rw [Nat.succ_add,den,den]
    let y := 4*x+1
    have hh := Nat.mul_le_mul_left c.a (ih y)
    rw [Nat.mul_add] at hh
    have hm := Nat.mul_le_mul_right (influence n) hs.a
    have ht : c.a * den c T (n+m) y ≤ c.a * den c T n y + 74358792*influence n :=
      hh.trans (Nat.add_le_add_left hm _)
    have h' := Nat.add_le_add_left ht (numerator c T x)
    rw [← Nat.add_assoc] at h'
    refine (Nat.div_le_div_right h').trans ?_
    unfold y
    rw [influence]
    unfold R
    omega

def reduced (c : Config) (T : ℕ → ℕ) (m x : ℕ) := den c T (20+m) x - 1

theorem reduced_le (hs : Suitable c) (hb : Bounded c T) (m x : ℕ) :
    reduced c T m x ≤ den c T 20 x := by
  have h := influence_bound hs hb 20 m x
  rw [tail_error] at h
  unfold reduced
  omega

theorem up_mono {a b : ℕ} (h : a ≤ b) (i : ℕ) : up a i ≤ up b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [up,up,ceilDiv,ceilDiv]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.mul_le_mul ih h) _) _)

theorem cheaper (hs : Suitable c) (hb : Bounded c T) (hu : x%3 ≠ 0)
    {d : ℕ} (hd : 0 < d) (he : d ≤ den c T 20 x) :
    val c T x ≤ up (ceilDiv (c.L*raw c T x) d) 16 := by
  unfold val
  apply up_mono
  have hp := (bounded_price hs hb hu).1
  rw [← ceiling_eq hp hd,← ceiling_eq hp (hd.trans_le he)]
  exact Nat.add_le_add_left (Nat.div_le_div_left he hd) _

theorem row_ok (hs : Suitable c) (hb : Bounded c T) (hu : x%3 ≠ 0)
    {d e f : ℕ} (h₀ : d ≤ den c T 20 x) (h₁ : e ≤ den c T 20 (x+c.n))
    (h₂ : f ≤ den c T 20 (x+2*c.n))
    (h : 0 < d ∧ 0 < e ∧ 0 < f ∧ up (ceilDiv (c.L * raw c T x) d) 16 +
        up (ceilDiv (c.L * raw c T x) e) 16 + up (ceilDiv (c.L * raw c T x) f) 16 ≤ c.peak) :
    row c T x = true := by
  have e1 : raw c T (x+c.n) = raw c T x := by simp [raw]
  have e2 : raw c T (x+2*c.n) = raw c T x := raw_shift _ _ _ _
  have h1 : (x+c.n)%3 ≠ 0 := by have := hs.ternary;omega
  have h2 : (x+2*c.n)%3 ≠ 0 := by have := hs.ternary;omega
  obtain ⟨hd,he,hf,hp⟩ := h
  have ha := cheaper hs hb hu hd h₀
  have hb' := cheaper hs hb h1 he h₁
  have hc := cheaper hs hb h2 hf h₂
  rw [e1] at hb'
  rw [e2] at hc
  simp only [row,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨hd.trans_le h₀,he.trans_le h₁⟩,hf.trans_le h₂⟩,
    (Nat.add_le_add (Nat.add_le_add ha hb') hc).trans hp⟩

#print axioms tail_error
#print axioms reduced_le
#print axioms row_ok
end CollatzLocal.Frugal.Rise
end

/-! The intermediate binary compression keeps spare positions through 8192,
and the final mask keeps exactly the first 6561. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise
open Batch Dyad PredictJet
set_option maxRecDepth 13000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4000000

variable {t k n x r j h i : ℕ}

theorem stencils (ht : 0 < t) (hk : k < 13) (hr : r < 2^(13-(k+1))) (hj : j < 2^k) :
    let h := 2^k
    let w := t*(2*h)
    let M := spread t k
    digit M (w*r+j) = base-1 ∧ digit M (w*r+(h+j)) = 0 ∧
    digit (M <<< (64*h)) (w*r+j) = 0 ∧ digit (M <<< (64*h)) (w*r+(h+j)) = base-1 := by
  have hw : 0 < t*(2*2^k) := Nat.mul_pos ht (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have hn : t*(2*2^k)*2^(13-(k+1)) = t*8192 := by
    rw [mul_assoc t,← pow_succ',← pow_add,show k+1+(13-(k+1))=13 by omega]
    rfl
  have hm : spread t k = (base^2^k-1) * stripes (t*(2*2^k)) (2^(13-(k+1))) := by
    unfold spread
    rw [bound_pow,bound_pow,bound_pow,← hn,stripes_formula hw]
  rw [hm]
  exact block_masks ht (Nat.pow_pos (by decide)) hr hj

theorem collect_spec (ht : 0 < t) (hk : k ≤ 13) (hr : r < 2^(13-k)) (hj : j < 2^k)
    (x : ℕ) : digit (collect t k x) (t*2^k*r+j) = digit x (t*(2^k*r+j)) := by
  induction k generalizing r j with
  | zero =>
    rw [pow_zero] at hj
    rw [collect,show j=0 by omega,Nat.add_zero,Nat.add_zero,mul_assoc]
  | succ k ih =>
    have hl : 2*r+1 < 2^(13-k) := by
      rw [show 13-k=13-(k+1)+1 by omega,pow_succ]
      omega
    rw [collect,pow_succ',digit_union,digit_mask,digit_mask]
    rw [pow_succ'] at hj
    by_cases hc : j < 2^k
    · obtain ⟨h₁,_,h₂,_⟩ := stencils ht hk hr hc
      rw [h₁,h₂,Nat.and_zero,Nat.or_zero,full_mask]
      rw [show t*(2*2^k)*r+j=t*2^k*(2*r)+j by ring, ih (by omega) (by omega) hc]
      congr 2
      ring
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 2^k ∧ j=2^k+i := ⟨j-2^k,by omega,by omega⟩
    obtain ⟨_,h₁,_,h₂⟩ := stencils ht hk hr hi
    rw [h₁,h₂,Nat.and_zero,Nat.zero_or,full_mask,unshift]
    have he : (t-1)*2^k + (t*(2*2^k)*r+(2^k+i)) = t*2^k*(2*r+1)+i := by
      have : t-1+1 = t := by omega
      calc
        _ = t*2^k*(2*r)+(t-1+1)*2^k+i := by ring
        _ = _ := by rw [this];ring
    rw [he, ih (by omega) hl hi]
    congr 2
    ring


theorem five_eq (x : ℕ) :
    timesFive x = x * stripes N 5 := by
  dsimp only [timesFive]
  rw [duplicate x N,shift_eq,show stripes N 5 = 1+base^N*stripes N 4 by rfl]
  ring

theorem five (hx : x < base^N) (hj : j < 5*N) :
    digit (timesFive x) j = digit x (j%N) := by
  have e := Nat.div_add_mod j N
  have h' := digit_stripes hx (show j/N < 5 from (Nat.div_lt_iff_lt_mul (by decide)).mpr hj)
    (Nat.mod_lt j (by decide : 0<N))
  rw [e,← five_eq] at h'
  exact h'

theorem pull_spec (hx : x < base^N) (ht : 0 < t) (hu : t ≤ 4) (c : ℕ) :
    pull t c x = vec N (fun i => digit x ((t*i+c)%N)) := by
  have hb : bound N = 2^(64*N) := by rw [bound_pow,base_two,← pow_mul]
  unfold pull
  rw [hb,Nat.and_two_pow_sub_one_eq_mod,← hb,bound_pow]
  refine digits_eq (Nat.mod_lt _ (Nat.pow_pos base_pos)) fun i hi => ?_
  rw [digit_clip _ hi]
  have ht' : c%N+t*i < 5*N := by
    have := Nat.mul_le_mul_right i hu
    have := Nat.mod_lt c (by decide : 0<N)
    omega
  have ha := collect_spec ht (k:=13) le_rfl (r:=0) (by decide)
    (j:=i) (hi.trans_le (by decide)) (timesFive x >>> (64*(c%N)))
  simp only [Nat.mul_zero,zero_add] at ha
  rw [ha,unshift,five hx ht',Nat.add_comm (c%N),Nat.add_mod_mod]

theorem pull_vec {v : ℕ → ℕ} (hv : Fits N v) (ht : 0 < t) (hu : t ≤ 4) (c : ℕ) :
    pull t c (vec N v) = vec N (fun i => v ((t*i+c)%N)) := by
  rw [pull_spec (vec_lt hv) ht hu c]
  exact vec_congr fun _ _ => digit_vec hv (Nat.mod_lt _ (by decide))

theorem band_vec {v : ℕ → ℕ} (hv : Fits N v) (hj : j < 3) :
    band (vec N v) j = vec K (fun i => v (j*K+i)) := by
  have hb : bound K = 2^(64*K) := by rw [bound_pow,base_two,← pow_mul]
  rw [band,hb,Nat.and_two_pow_sub_one_eq_mod,← hb,bound_pow]
  refine digits_eq (Nat.mod_lt _ (Nat.pow_pos base_pos)) fun i hi => ?_
  have hl : j*K+i<N := by unfold N K at *; omega
  rw [digit_clip _ hi,unshift,digit_vec hv hl]

theorem shrink_vec {v : ℕ → ℕ} (hv : ∀ i<N, v i < 2^62) :
    shrink (vec N v) = vec N (fun i => v i/2^28) := by
  have hf : Fits N v := fun i hi => (hv i hi).trans (by decide)
  rw [shrink,slice_eq _ _ (by decide : 28+34≤64)]
  refine vec_congr fun i hi => ?_
  rw [digit_vec hf hi,Nat.mod_eq_of_lt (show v i/2^28<2^34 by have := hv i hi;omega)]

#print axioms pull_vec
#print axioms band_vec
#print axioms shrink_vec
end CollatzLocal.Frugal.Rise
end

/-! Affine access to natural first-child coordinates and the exact one-step
updates of the discounted denominators. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
set_option maxHeartbeats 3400000
set_option maxRecDepth 14000
set_option exponentiation.threshold 4000000

variable {c : Config} {s z x n t : ℕ} {W : ℕ → ℕ}

structure Pages (c : Config) (s : ℕ) (W : ℕ → ℕ) : Prop where
  suit : Suitable c
  stride : c.n = s*N
  range : c.vf ≤ c.vmax
  triple : s % 3 = 0
  within : ∀ i<s, i%3 ≠ 0 → size c (W i) = true

theorem size_eq {a : ℕ} (hs : Suitable c) (hr : c.vf ≤ c.vmax) (h : size c a = true) :
    a < base^N ∧ ∀ j<N, c.vf ≤ digit a j ∧ digit a j ≤ c.vmax := by
  simp only [size,caps,Bool.and_eq_true,beq_iff_eq] at h
  have he := h.1.1
  rw [copies] at he
  have hm : a ≤ vec N (fun _ => 2^34-1) := by
    conv => lhs;rw [← he]
    exact Nat.and_le_right
  have hb : a < base^N := hm.trans_lt (vec_lt (const_fits (by decide)))
  have hx (j : ℕ) (hj : j<N) : digit a j < high := by
    have h' := congrArg (fun t => digit t j) he
    rw [digit_mask,digit_vec (const_fits (by decide : 2^34-1<base)) hj] at h'
    have ht : digit a j &&& (2^34-1) ≤ 2^34-1 := Nat.and_le_right
    rw [h'] at ht
    exact ht.trans_lt (by decide)
  -- Both comparisons refer to the very same uncompressed digits.
  have h₁ := h.1.2
  have h₂ := h.2
  rw [copies,← vec_digit hb] at h₁ h₂
  have hu := leAll_spec hx (g:=fun _ => c.vmax)
      (fun _ _ => hs.cap.trans_lt (by decide)) h₂
  have hl : c.vf < high := hr.trans_lt (hs.cap.trans_lt (by decide))
  exact ⟨hb,fun j hj => ⟨leAll_spec (f:=fun _ => c.vf) (fun _ _ => hl) hx h₁ j hj,hu j hj⟩⟩

namespace Pages
variable (p : Pages c s W)

include p

theorem pos : 0 < s := by
  have h := p.suit.pos
  rw [p.stride] at h
  by_contra! ht
  rw [show s=0 by omega,zero_mul] at h
  omega

theorem units (hz : z%3 ≠ 0) : z%s%3 ≠ 0 := by
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero p.triple)]
  exact hz

omit p in
theorem val_eq (s : ℕ) (W : ℕ → ℕ) (z : ℕ) :
    expand s W z = digit (W (z%s)) (z/s) := by
  rw [expand,digit,Nat.shiftRight_eq_div_pow,base_two,← pow_mul]

theorem all : Bounded c (expand s W) := by
  intro z hz hu
  have hm := p.within _ (Nat.mod_lt z p.pos) (p.units hu)
  rw [val_eq]
  apply (size_eq p.suit p.range hm).2
  rw [p.stride,Nat.mul_comm] at hz
  exact (Nat.div_lt_iff_lt_mul p.pos).mpr hz

theorem read_raw (z : ℕ) (t : ℕ) :
    raw c (expand s W) (z+s*t) = digit (W (z%s)) ((t+z/s)%N) := by
  rw [raw,val_eq,p.stride,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
    Nat.add_mul_mod_self_left,Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ p.pos,Nat.add_comm (z/s)]

theorem raw_vec (hu : z%3 ≠ 0) (ht : 0<t) (ht' : t ≤ 4) :
    get s W z t = vec N (fun j => raw c (expand s W) (z+s*(t*j))) := by
  have h := p.within _ (Nat.mod_lt z p.pos) (p.units hu)
  rw [get,pull_spec (size_eq p.suit p.range h).1 ht ht']
  exact vec_congr fun j _ => (p.read_raw z (t*j)).symm

theorem raw_step (z i : ℕ) :
    raw c (expand s W) (z+s*(i%N)) = raw c (expand s W) (z+s*i) := by
  rw [p.read_raw,p.read_raw,Nat.mod_add_mod]

theorem read_vec (z : ℕ) (ht : 0<t) (hu : t ≤ 4) :
    read c s W z t = vec N (fun j => readLower c (expand s W) (z+s*(t*j))) := by
  have e (j : ℕ) : (z+s*(t*j))%3 = z%3 := by
    simp [Nat.add_mod,Nat.mul_mod,p.triple]
  rw [read]
  split
  next hz =>
    have hw : (4*z+1)%3 ≠ 0 := by omega
    let q := fun i => raw c (expand s W) (4*z+1+s*(4*i))
    have hq (i : ℕ) : q i ≤ 2^32 := by
      have h : (4*z+1+s*(4*i))%3 ≠ 0 := by
        rw [Nat.add_mod,Nat.mul_mod s, p.triple]
        simpa using hw
      exact (raw_bound p.suit p.all h).2.trans p.suit.cap
    have hf : Fits N q := fun i _ => (hq i).trans_lt (by decide)
    have hg (i : ℕ) (_ : i<N) : c.a * q ((t*i+0)%N) < 2^62 :=
      (Nat.mul_le_mul p.suit.a (hq _)).trans_lt (by decide)
    rw [p.raw_vec hw (by decide) (by decide),pull_vec hf ht hu,vec_mul,shrink_vec hg]
    refine vec_congr fun i _ => ?_
    rw [readLower,e i,ite_eq_left hz]
    unfold q
    rw [Nat.add_zero (t*i), ← p.raw_step (4*z+1) (4*((t*i)%N)), Nat.mul_mod_mod, p.raw_step,
      show 4*(z+s*(t*i))+1=4*z+1+s*(4*(t*i)) by ring]
    rfl
  next hz =>
    rw [p.raw_vec hz ht hu]
    exact vec_congr fun i _ => by rw [readLower,e i,ite_eq_right hz]

theorem num_vec (x : ℕ) :
    num c s W x = vec N (fun j => numerator c (expand s W) (x+3*s*j)) := by
  have h (j : ℕ) : (x+3*s*j)%3=x%3 := by rw [mul_assoc,Nat.add_mul_mod_self_left]
  have g (j : ℕ) : (x+3*s*j)/3=x/3+s*j := by
    rw [mul_assoc,Nat.add_mul_div_left _ _ (by decide)]
  unfold num
  split
  next ha =>
    rw [p.read_vec _ (by decide) (by decide),vec_mul]
    exact vec_congr fun j _ => by
      rw [numerator,h,ite_eq_left ha,g,show 4*(x/3+s*j)+1=4*(x/3)+1+s*(4*j) by ring]
  next ha =>
    split
    next hb =>
      rw [p.read_vec _ (by decide) (by decide),vec_mul]
      exact vec_congr fun j _ => by
        rw [numerator,h,ite_eq_right ha,ite_eq_left hb,g,show 2*(x/3+s*j)+1=2*(x/3)+1+s*(2*j) by ring]
    next hb =>
      rw [← vec_zero N]
      exact vec_congr fun j _ => by rw [numerator,h,ite_eq_right ha,ite_eq_right hb]

#print axioms all
#print axioms num_vec
end Pages
end CollatzLocal.Frugal.Rise
end

/-! The packed walk computes the full discounted sum simultaneously on
each residue in a progression. At a test, one pass supplies three lifts. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
set_option exponentiation.threshold 4000000

variable {c : Config} {T W : ℕ → ℕ} {s x t : ℕ}

theorem lower_jump (h : Suitable c) (x k : Nat) :
    readLower c T (x+k*c.n) = readLower c T x := by
  have hm : (x+k*c.n)%3=x%3 := by simp [Nat.add_mod, Nat.mul_mod, h.ternary]
  unfold readLower
  rw [hm, raw_shift, show 4*(x+k*c.n)+1=4*x+1+(4*k)*c.n by
      rw [Nat.mul_add, Nat.mul_assoc]; omega, raw_shift]

theorem numerator_jump (h : Suitable c) (x k : Nat) :
    numerator c T (x+3*(k*c.n)) = numerator c T x := by
  unfold numerator
  rw [show (x+3*(k*c.n))%3=x%3 by omega,
      show (x+3*(k*c.n))/3=x/3+k*c.n by omega,
      show 4*(x/3+k*c.n)+1=4*(x/3)+1+(4*k)*c.n by
        rw [Nat.mul_add, Nat.mul_assoc]; omega,
      show 2*(x/3+k*c.n)+1=2*(x/3)+1+(2*k)*c.n by
        rw [Nat.mul_add, Nat.mul_assoc]; omega,lower_jump h,lower_jump h]

theorem den_jump (h : Suitable c) (m x k : Nat) :
    den c T m (x+3*(k*c.n)) = den c T m x := by
  induction m generalizing x k with
  | zero => rfl
  | succ m ih =>
    rw [den, den, numerator_jump h,
        show 4*(x+3*(k*c.n))+1=4*x+1+3*((4*k)*c.n) by
          rw [Nat.mul_assoc 4 k]; omega, ih]


namespace Pages
variable (p : Pages c s W)

def line (s x j : ℕ) := x + 3*s*j

theorem line_mod (s x j : ℕ) : line s x j%3 = x%3 := by
  rw [line,mul_assoc,Nat.add_mul_mod_self_left]

include p

theorem carry (t x j : ℕ) :
    den c (expand s W) t (line s (jump s x) ((4*j+(4*x+1)/(3*s))%N)) =
    den c (expand s W) t (4*line s x j+1) := by
  let v := 4*j+(4*x+1)/(3*s)
  let z := line s (jump s x) (v%N)
  have he : 4*line s x j+1 = z + 3*((v/N)*c.n) := by
    rw [p.stride]
    calc
      _ = (4*x+1)%(3*s) + 3*s*(4*j+(4*x+1)/(3*s)) := by
        have h := Nat.mod_add_div (4*x+1) (3*s)
        unfold line
        rw [mul_add (3*s), add_left_comm _ (3*s*(4*j)), h]
        ring
      _ = (4*x+1)%(3*s) + 3*s*(v%N+N*(v/N)) := by rw [Nat.mod_add_div]
      _ = _ := by unfold z line jump;ring
  rw [he,den_jump p.suit]

theorem advance (t x : ℕ) :
    next c s W x (vec N (fun j => den c (expand s W) t (line s (jump s x) j))) =
      vec N (fun j => den c (expand s W) (t+1) (line s x j)) := by
  have hf : Fits N (fun j => den c (expand s W) t (line s (jump s x) j)) :=
    fun _ _ => (den_cap p.suit p.all _ _).trans (by decide)
  rw [next,p.num_vec,pull_vec hf (by decide) (by decide),vec_mul,vec_sum]
  have hp (j : ℕ) (_ : j<N) :
      numerator c (expand s W) (x+3*s*j) + c.a * den c (expand s W) t
        (line s (jump s x) ((4*j+(4*x+1)/(3*s))%N)) < 2^62 := by
    exact (Nat.add_le_add (numerator_cap p.suit p.all _)
      (Nat.mul_le_mul p.suit.a (den_cap p.suit p.all t _).le)).trans_lt (by decide)
  rw [shrink_vec hp]
  exact vec_congr fun j _ => by rw [p.carry]; rfl

theorem pre_eq (t x : ℕ) :
    pre c s W t x = vec N (fun j => den c (expand s W) t (line s x j)) := by
  induction t generalizing x with
  | zero => simp only [pre,den,vec_zero]
  | succ t ih => rw [pre,ih,p.advance]

theorem test_eq (x t : ℕ)
    (h : rowTest c s W x (vec N (fun j => den c (expand s W) (20+t) (line s x j))) = true)
    (hu : x%3 ≠ 0) :
    ∀ j<K, row c (expand s W) (line s x j) = true := by
  let D := fun j => den c (expand s W) (20+t) (line s x j)
  let d := fun j => D j - 1
  let u := fun j => raw c (expand s W) (x+s*(3*j))
  have hv (j : ℕ) : (line s x j)%3 ≠ 0 := by rw [line_mod]; exact hu
  have he (j : ℕ) : u j = raw c (expand s W) (line s x j) := by
    rw [show line s x j=x+s*(3*j) by unfold line; ring]
  have hf : Fits N u := fun j _ => by
    rw [he]
    exact ((raw_bound p.suit p.all (hv j)).2.trans p.suit.cap).trans_lt (by decide)
  have hd (j : ℕ) : D j < 2^34 := den_cap p.suit p.all _ _
  have h₀ (j : ℕ) (_ : j<N) : D j < high := (hd j).trans (by decide)
  simp only [rowTest,Bool.or_eq_true,beq_iff_eq,hu,false_or,Bool.and_eq_true] at h
  have hp := h.1
  rw [ones] at hp
  have hl := leAll_spec (f:=fun _ => 1) (fun _ _ => by decide) h₀ hp
  have h₁ : Fits N d := fun j _ => ((Nat.sub_le ..).trans_lt (hd j)).trans (by decide)
  have ht := h.2
  rw [p.raw_vec hu (by decide) (by decide),band_vec hf (by decide),vec_mul,
    ones,vec_diff hl,band_vec h₁ (by decide),band_vec h₁ (by decide),band_vec h₁ (by decide)] at ht
  let v := fun j => c.L*u (0*K+j)
  have hf' (j : ℕ) : 1 ≤ v j ∧ v j < high := by
    unfold v
    rw [he]
    exact bounded_price p.suit p.all (hv _)
  have h₂ (a : ℕ) (j : ℕ) (_ : j<K) : d (a*K+j) < 2^34 :=
    (Nat.sub_le ..).trans_lt (hd _)
  intro j hj
  have h₃ := judge_eq (fun j _ => (hf' j).1) (fun j _ => (hf' j).2)
    (h₂ 0) (h₂ 1) (h₂ 2) p.suit.peak ht j hj
  have hj' (a : ℕ) : d (a*K+j) ≤ den c (expand s W) 20 (line s x j+a*c.n) := by
    have h' : line s x j+a*c.n = line s x (a*K+j) := by
      rw [p.stride]
      unfold N line K
      ring
    rw [h']
    exact reduced_le p.suit p.all _ _
  simp only [v,zero_mul,zero_add,he] at h₃
  have h₄ := hj' 0
  have h₅ := hj' 1
  simp only [zero_mul,zero_add,add_zero] at h₄
  rw [one_mul c.n] at h₅
  exact row_ok p.suit p.all (hv j) h₄ h₅ (hj' 2) h₃

theorem walk (t x : ℕ) :
    (sweep c s W t x).1 =
      vec N (fun j => den c (expand s W) (19+t) (line s x j)) := by
  induction t generalizing x with
  | zero => rw [sweep];exact p.pre_eq _ _
  | succ t ih =>
    rw [sweep]
    dsimp only
    rw [ih,p.advance,Nat.add_assoc 19 t 1]

theorem covers (t x : ℕ) (h : (sweep c s W t x).2 = true) :
    ∀ i<t, ∀ j<K, let y := (jump s)^[i] x
    y%3 ≠ 0 → row c (expand s W) (line s y j) = true := by
  induction t generalizing x with
  | zero => intro i hi;omega
  | succ t ih =>
    rw [sweep] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    intro i hi j hj
    cases i with
    | zero =>
      have h₀ := h.2
      rw [p.walk,p.advance,show 19+t+1=20+t by omega] at h₀
      exact fun h' => p.test_eq x t h₀ h' j hj
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih (jump s x) h.1 i (by omega) j hj

#print axioms advance
#print axioms test_eq
#print axioms covers
end Pages
end CollatzLocal.Frugal.Rise
end

/-! From contiguous sweeps to the full trit grid. Short or exact rows
can be inserted at any position. The proof uses no distribution claim. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option exponentiation.threshold 4500000

variable {c : Config} {W : ℕ → ℕ} {s x w t k : ℕ}

def Section (c : Config) (s : ℕ) (W : ℕ → ℕ) (x t : ℕ) : Prop :=
  ∀ i<t, ∀ j<K, let z := (jump s)^[i] x
    z%3 ≠ 0 → row c (expand s W) (Pages.line s z j) = true

theorem Section.append {y : ℕ}
    (h : Section c s W x k) (hn : (jump s)^[k] x = y)
    (h' : Section c s W y t) : Section c s W x (k+t) := by
  intro i hi j hj
  rcases lt_or_ge i k with hk|hk
  · exact h _ hk _ hj
  have e : (jump s)^[i] x = (jump s)^[i-k] y := by
    rw [← hn,← Function.iterate_add_apply,Nat.sub_add_cancel hk]
  dsimp only
  rw [e]
  exact h' _ (by omega) _ hj

theorem Section.priced (p : Pages c s W) (h : (sweep c s W t x).2 = true) :
    Section c s W x t := p.covers t x h

theorem jump_mod (s x : ℕ) : jump s (x%(3*s)) = (4*x+1)%(3*s) := by
  unfold jump
  rw [← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod]

theorem orbit (s t : ℕ) : (jump s)^[t] 0 = Sibling.core t % (3*s) := by
  induction t with
  | zero => rw [Function.iterate_zero_apply,Sibling.core,Nat.zero_mod]
  | succ t ih => rw [Function.iterate_succ_apply',ih,jump_mod,Sibling.step]

theorem reached (hs : 3*s = 3^w) (hx : x<3*s) :
    ∃ i<3*s, (jump s)^[i] 0 = x := by
  obtain ⟨i,hi,he⟩ := Sibling.covers (w:=w) (x:=x) (hx.trans_eq hs)
  exact ⟨i,hi.trans_eq hs.symm,by rw [orbit,hs,he]⟩

theorem Pages.checked (p : Pages c s W) (hs : 3*s = 3^w) (h : Section c s W 0 (3*s)) :
    Checked c (expand s W) := by
  have hq := p.suit
  refine ⟨hq.pos,hq.ternary,hq.lower,hq.larger,(block_iff ..).mpr ?_⟩
  intro z _ hz
  rw [zero_add] at hz
  by_cases hu : z%3=0
  · simp [atRow,hu]
  have hp : 0 < 3*s := Nat.mul_pos (by decide) p.pos
  have hm : c.n = K*(3*s) := by rw [p.stride];unfold N K;ring
  have hj : z/(3*s) < K := (Nat.div_lt_iff_lt_mul hp).mpr (hz.trans_eq hm)
  obtain ⟨i,hi,he⟩ := reached hs (Nat.mod_lt z hp)
  have ha := h i hi (z/(3*s)) hj
  have hb : z%(3*s)%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 3 s)];exact hu
  dsimp only at ha
  rw [he,Pages.line,Nat.mod_add_div] at ha
  have hr := p.all _ hz hu
  simp only [atRow,beq_iff_eq,hu,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    false_or]
  exact ⟨hr,ha hb⟩

#print axioms Section.append
#print axioms Section.priced
#print axioms Pages.checked
end CollatzLocal.Frugal.Rise
end

