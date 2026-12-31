module

public import D37ForwardWait
public import D37ForwardWindow
import all D37ClockLowerBand
import Mathlib.Analysis.Complex.ExponentialBounds
import all ResetWait
import all NearVariation
public import ResetBand

/-! The smoothed edge supplies a second bound on the width of the monotone
test. One factor of the squared width is integrated over starting times
and the second is paid with this uniform bound. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked Fourth Active Smooth
open JointClock.Near (width avg_mono avg_const avg_sub breakdown width_sum)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {R u b K D k : ℕ}

private theorem edge_shift (hk : D^2 ≤ 3*k+1) (hd : 0 < D) (t r : ℕ) :
    waitAvg (k+1) (edge K) (t+r) ≤ waitAvg (k+1) (edge K) t + (r:ℝ) / (2*D:ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hz := Smooth.add_atom (edge_test K) (edge_test K) hk hd (t+r+1) (t+r)
      (2*K - (t+r+1+16000)) (by
        intro i
        unfold edge Smooth.atom
        split_ifs <;> first | omega | norm_num)
    rw [← Nat.add_assoc,Nat.cast_succ,add_div]
    linarith only [hz,ih]

private theorem place {J : ℕ} (hb : K ≤ b + J) (hJ : 102753 ≤ J)
    (hr : R ≤ 2*u) (S : ℕ) :
    ∃ D : ℕ, width (waitAvg b (edge K)) u R S * (D:ℝ) ≤ R ∧
      3*(K-102753) ≤ (D+1)^2 + 2 + 3*(J-102753) := by
  cases b with
  | zero => exact ⟨0,by simp,by omega⟩
  | succ k =>
    let D := Nat.sqrt (3*k+1)
    have hl : D^2 ≤ 3*k+1 := by rw [sq]; exact Nat.sqrt_le _
    have hu : 3*k+1 < (D+1)^2 := Nat.lt_succ_sqrt' _
    refine ⟨D,?_,by omega⟩
    rcases Nat.eq_zero_or_pos D with h | h
    · simp [h]
    have hp : (0:ℝ) < D := by exact_mod_cast h
    have h' := edge_shift (K := K) hl h (S+(2*u-R)) (2*R)
    rw [show S+(2*u-R)+2*R = S+(2*u+R) by omega, Nat.cast_mul, Nat.cast_ofNat] at h'
    have h'' := (le_div_iff₀ (by positivity : 0 < 2*(D:ℝ))).mp (sub_le_iff_le_add'.mpr h')
    rw [width]
    linarith only [h'']

theorem edge_width {J t : ℕ} (hK : 102753 < K) (hb : K ≤ b + J) (hJ : 102753 ≤ J)
    (ht : (R+1)^2 + 2 + 3*(J-102753) ≤ 3*t^2) (u S : ℕ) (hr : R ≤ 2*u) :
    width (waitAvg b (edge K)) u R S ≤ t * x K := by
  let δ := width (waitAvg b (edge K)) u R S
  have hh := (edge_test K).avg b
  have hδ : 0 ≤ δ := sub_nonneg.mpr (avg_mono (edge_test K) (edge_mono K) b
    (by omega : S+(2*u-R) ≤ S+(2*u+R)))
  have h1 : δ ≤ 1 := (sub_le_self _ (hh _).1).trans (hh _).2
  obtain ⟨D,ha,hb'⟩ := place hb hJ hr S
  have ha' : δ*((D:ℝ)+1) ≤ (R:ℝ)+1 := by rw [mul_add,mul_one]; exact add_le_add ha h1
  have hd := pow_le_pow_left₀ (mul_nonneg hδ (add_nonneg (Nat.cast_nonneg D) zero_le_one)) ha' 2
  rw [mul_pow] at hd
  have hf : (3:ℝ)*((K-102753:ℕ):ℝ) ≤ ((D:ℝ)+1)^2 + 2 + 3*((J-102753:ℕ):ℝ) :=
    by exact_mod_cast hb'
  have hg : ((R:ℝ)+1)^2 + 2 + 3*((J-102753:ℕ):ℝ) ≤ 3*(t:ℝ)^2 := by exact_mod_cast ht
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ h1 2)
    (add_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg (J-102753))))
  have hn : (0:ℝ) < ((K-102753:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  change δ ≤ (t:ℝ) * x K
  rw [x,← mul_div_assoc,mul_one,le_div_iff₀ (Real.sqrt_pos.2 hn)]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg t)
  rw [mul_pow,Real.sq_sqrt hn.le]
  linarith only [hd,hg,he,mul_le_mul_of_nonneg_left hf (sq_nonneg δ)]

variable {s : ℕ} {x : ResidueGroup s} {F : ℕ → ℝ} {z : ℝ}

private theorem small_exp {x : ℝ} (h : x ≤ -32) : Real.exp x ≤ 1 / (2 * (11*10 ^ 12)) := by
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_neg, show (32 : ℝ) = ↑(32 : ℕ) * (1 : ℝ) by norm_num,
    Real.exp_nat_mul, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    ((by norm_num : (2 : ℝ) * (11*10 ^ 12) ≤ 2.7 ^ 32).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 32))

theorem outside32 (hs : R < 2*s) (hp : 0 < R) (hr : 32 * (4*s + 2*R) ≤ (R - 1) ^ 2) :
    1 - waitAvg s (keptMark s R) 0 ≤ 1 / (11*10 ^ 12) := by
  have hr' : 32 * (4*(s : ℝ) + 2*R) ≤ (↑(R - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hr
  rw [Nat.cast_sub hp, Nat.cast_one] at hr'
  have hx : 0 ≤ ((R : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hp
    linarith
  have h₁ := waitAvg_interval (t := 0) (L := 2*s-R) (R := 2*s+R) (kept_test s R) s
    (fun i hl hu => by rw [Nat.zero_add, keptMark, ite_eq_left (show inside s R i from ⟨hl,hu⟩)])
  have hlt : (0 : ℝ) < (↑(2*s-R : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt : (0 : ℝ) < (↑(2*s+R : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ := (waitAvg_too_early (n := s) (L := 2*s-R) (by omega) hx
    (by rw [Nat.cast_sub hs.le]; push_cast; linarith)).trans
    (small_exp (by
      rw [div_le_iff₀ hlt, Nat.cast_sub hs.le]
      push_cast
      linarith only [hr',Nat.cast_nonneg (α := ℝ) R]))
  have h₃ := (waitAvg_too_late (n := s) (L := 2*s+R) (by omega) hx
    (by push_cast; linarith)).trans
    (small_exp (by rw [div_le_iff₀ hgt]; push_cast; linarith only [hr']))
  linarith only [h₁,h₂,h₃]

theorem transform (hp : ForecastPower.Primitive) (hs : 1158 ≤ s) (hu : u ≤ 65000)
    (hr : 0 < R) (hr' : R < 2*u) (hc : 32*(4*u+2*R) ≤ (R-1)^2)
    (hbu : s + b = u) (hf : ForecastTest F) (hm : Monotone F)
    (S : ℕ) (hw : width F u R S ≤ z) (hx : IsUnit x) :
    ‖dft s x (fun n => (waitAvg b F (S+n) : ℂ))‖ ^ 2 ≤
      (4 + (580 + 21025*z) * width F u R S) / (s : ℝ) ^ 5 := by
  let L := F (S+(2*u-R))
  let U := F (S+(2*u+R))
  let Q := keptMark u R
  have hq : ForecastTest Q := kept_test u R
  have hl : 0 ≤ L := (hf _).1
  have hu' : U ≤ 1 := (hf _).2
  have ho : L ≤ U := hm (by omega : S+(2*u-R) ≤ S+(2*u+R))
  have hh (n : ℕ) : L - F (S+n) ≤ 1 - Q n ∧ F (S+n) - U ≤ 1 - Q n := by
    unfold Q keptMark
    split
    · rename_i h
      unfold inside at h
      have lo : L ≤ F (S+n) := hm (by omega : S+(2*u-R) ≤ S+n)
      have hi : F (S+n) ≤ U := hm (by omega : S+n ≤ S+(2*u+R))
      constructor <;> linarith only [lo,hi]
    constructor <;> linarith only [hl,ho,hu',(hf (S+n)).1,(hf (S+n)).2]
  have ha (n : ℕ) : L - waitAvg b F (S+n) ≤ 1 - waitAvg b Q n ∧
      waitAvg b F (S+n) - U ≤ 1 - waitAvg b Q n := by
    have hf' : ForecastTest (fun i => F (S+i)) := fun i => hf _
    have l := avg_sub (fun _ => ⟨hl,ho.trans hu'⟩ : ForecastTest (fun _ => L)) hf' hq
      (fun i => (hh i).1) b n
    have r := avg_sub hf' (fun _ => ⟨hl.trans ho,hu'⟩ : ForecastTest (fun _ => U)) hq
      (fun i => (hh i).2) b n
    have he : waitAvg b (fun i => F (S+i)) n = waitAvg b F (S+n) := by
      simp only [waitAvg, Nat.add_assoc]
    rw [JointClock.Near.avg_const,he] at l
    rw [JointClock.Near.avg_const,he] at r
    exact ⟨l,r⟩
  let d := √((s : ℝ)^5)
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hd : 0 < d := by unfold d; positivity
  have he : d ^ 2 = (s : ℝ)^5 := Real.sq_sqrt (by positivity)
  have hb : Bound s (290 / d) := by
    intro y hy f hf
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,he]
    exact Lower.sharper hs hy hf
  have href : ‖refLawDft s x‖ ≤ 1.6 / d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, he]
    exact (hp s (by omega) x hx).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hcost : 1 / (11*10^12 : ℝ) ≤ 0.1 / d := by
    have hd' : d ≤ 1100000000000 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [he]
      exact (pow_le_pow_left₀ hs'.le
        (by exact_mod_cast (show s ≤ 65000 by omega) : (s : ℝ) ≤ 65000) 5).trans (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) hd]
    linarith only [hd']
  let δ := (U-L)/2 + 0.001
  have hd' : 0 < δ := by unfold δ; linarith only [ho]
  have hv := breakdown (fun n => waitAvg b F (S+n)) (hq.avg b) hl hu' ho hd'
    (by unfold δ; linarith only) ha hx hb
  rw [← waitAvg_add hq, hbu] at hv
  have hbound := hv.trans (add_le_add
    (add_le_add href le_rfl) ((outside32 hr' hr hc).trans hcost))
  refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
  have hh' : 1.6 / d + δ * (290 / d) + 0.1 / d ≤ (2 + 145 * (U-L)) / d := by
    rw [← mul_div_assoc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by unfold δ; linarith only [ho]) hd.le
  refine (pow_le_pow_left₀ ((norm_nonneg _).trans hbound) hh' 2).trans ?_
  rw [div_pow,he]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  change (2 + 145 * (U-L)) ^ 2 ≤ 4 + (580 + 21025*z) * (U-L)
  change U-L ≤ z at hw
  linarith only [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr ho)]

variable {m n H W q T : ℕ}

structure Safe (m n H W R : ℕ) : Prop where
  step : m < n
  large : 19000 ≤ H
  size : 317*n ≤ 200*H
  width : 7*45*H ≤ 20*W^2
  starts : 1158 + winHi H W ≤ m
  stops : n - winLo H W ≤ 65000
  radius : 0 < R
  fits : R < 2*(m - winHi H W)
  tail : 32*(4*(n - winLo H W) + 2*R) ≤ (R-1)^2

structure Cover (m H W T : ℕ) : Prop where
  parity : 2*Window.mid H = H+60
  grid : H ≤ 64*T^2
  size : 0 < T
  depth : 104*T ≤ Window.center m H
  reach : W+30 < 36*T

noncomputable def unitPrice (z : ℝ) (F : ℕ → ℝ) (u R S : ℕ) : ℝ :=
  4 + (580 + 21025*z) * width F u R S

theorem unitPrice_nonneg (hz : 0 ≤ z) (hm : Monotone F) (u R S : ℕ) : 0 ≤ unitPrice z F u R S := by
  have hh : 0 ≤ width F u R S := sub_nonneg.mpr (hm (by omega : S+(2*u-R) ≤ S+(2*u+R)))
  unfold unitPrice
  positivity

noncomputable def priceSum (z : ℝ) (c R : ℕ) : ℝ := 4 * c + (2*(580 + 21025*z)) * R

noncomputable def energy (z : ℝ) (m H T c R : ℕ) : ℝ :=
  4050*T*priceSum z c R / (Window.center m H:ℝ)^5

noncomputable def localCost (z : ℝ) (m n H W R S : ℕ) (F : ℕ → ℝ) : ℝ :=
  (∑ d ∈ Icc (winLo H W) (winHi H W),
      unitPrice z F (n-d) R (S+H) / ((m + 1 - d : ℕ) : ℝ)^5 / tax H d) * 250

private theorem integral {c : ℕ} (hz : 0 ≤ z) (hs : Safe m n H W R) (hl : Cover m H W T) :
    (∑ d ∈ Icc (winLo H W) (winHi H W),
      priceSum z c R / ((m + 1 - d : ℕ) : ℝ)^5 / tax H d) * 250 ≤ energy z m H T c R := by
  have hh : 0 ≤ priceSum z c R := by unfold priceSum; positivity
  have hw := Window.integrated (by have := hs.large; omega : 0 < H)
    hl.parity hl.grid hl.size hl.depth hl.reach
  have he (d : ℕ) : priceSum z c R / ((m+1-d:ℕ):ℝ)^5 / tax H d =
      priceSum z c R * Window.unit m H d := by
    rw [Window.unit,← mul_div_assoc,← mul_div_assoc,mul_one]
  simp only [he,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hh)
    (by norm_num : (0:ℝ) ≤ 250)).trans_eq (by unfold energy; ring)

theorem integrated (hz : 0 ≤ z) (hs : Safe m n H W R) (hl : Cover m H W T)
    (hf : ForecastTest F) (hm : Monotone F)
    (V : Finset ℕ) : ∑ S ∈ V, localCost z m n H W R S F ≤ energy z m H T V.card R := by
  unfold localCost
  rw [← sum_mul,sum_comm]
  refine le_trans ?_ (integral hz hs hl)
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun d hd => ?_) (by norm_num)
  have hd' := (mem_Icc.mp hd).2
  have he := hs.fits
  have hl := hs.step
  have hw := width_sum hf hm V (n-d) R H (by omega)
  rw [← sum_div,← sum_div]
  refine div_le_div_of_nonneg_right ?_ (tax_pos _ _).le
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [unitPrice,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,priceSum]
  linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (580+21025*z:ℝ))]

private theorem residue_bound (hp : ForecastPower.Primitive) (hs : Safe m n H W R)
    (hn : n ≤ q) (hf : ForecastTest F) (hm : Monotone F) (hz : 0 ≤ z)
    (hwidth : ∀ u S, R ≤ 2*u → width (waitAvg (q-n) F) u R S ≤ z) (S : ℕ)
    {a d : ℕ} (ha : m < a) (ht : a ≤ n) (hd : d ∈ Icc (winLo H W) (winHi H W))
    (x : ResidueGroup (q-d)) (hx : IsUnit x) :
    ‖lawFT (suffixLaw (q-d) S F) (3 ^ ((q-d)-(a-d)) * x)‖ ^ 2 ≤
      unitPrice z (waitAvg (q-n) F) (n-d) R S / ((m+1-d : ℕ) : ℝ)^5 := by
  have hk := Nat.sub_le_sub_right (ht.trans hn) d
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  have h₃ := hs.starts
  have h₄ := hs.stops
  have h₅ := hs.fits
  have hc := hs.tail
  have he : (q-d) - (a-d) = (n-a)+(q-n) := by omega
  rw [lawFT_lift_any hk _ _ (suffixLaw_proj hk S hf) x, suffixLaw_fourier _ (hf.avg _)]
  rw [he, waitAvg_add hf]
  have hmon := avg_mono hf hm (q-n)
  refine (transform hp (by omega : 1158 ≤ a-d) (by omega : n-d ≤ 65000) hs.radius
    (by omega) (by omega) (by omega : a-d+(n-a) = n-d) (hf.avg _) hmon S (hwidth _ S (by omega)) (hx.map _)).trans ?_
  exact div_le_div_of_nonneg_left (unitPrice_nonneg hz hmon _ _ _)
    (pow_pos (Nat.cast_pos.mpr (by omega)) _)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)

theorem band (hp : ForecastPower.Primitive) (hs : Safe m n H W R)
    (hn : n ≤ q) (hf : ForecastTest F) (hm : Monotone F) (hz : 0 ≤ z)
    (hwidth : ∀ u S, R ≤ 2*u → width (waitAvg (q-n) F) u R S ≤ z) (S : ℕ) :
    BandBound m n (suffixLaw q S F)
      (localCost z m n H W R S (waitAvg (q-n) F)) (2 * (2 / 2 ^ 44)) := by
  have hmn := hs.step
  have hsize : 3 ^ n ≤ 2 ^ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 200, pow_mul]
    calc
      (3 ^ 200) ^ n ≤ (2 ^ 317) ^ n := Nat.pow_le_pow_left (by decide +kernel) _
      _ ≤ 2 ^ (H * 200) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by have := hs.size; omega)
  let V := goodHeads (2 ^ 44) H W
  let I := Icc (winLo H W) (winHi H W)
  let tails := fun d => suffixLaw (q-d) (S+H) F
  have hi (w : BWord) (hw : w ∈ V) : ones w ∈ I := mem_Icc.mpr (mem_goodHeads.mp hw).2.2
  have ht := hs.starts
  have hd (d : ℕ) (hi : d ∈ I) : d < m := by have := (mem_Icc.mp hi).2; omega
  have hcap : (∑ d ∈ I, tax H d * residueAvg n (fun y => headDensity n H V d y ^ 2)) ≤ 250 :=
    Head.energy hs.large hsize (goodHeads_subset_safe _ _ _) I
  let C := ∑ d ∈ I, unitPrice z (waitAvg (q-n) F) (n-d) R (S+H) / ((m + 1 - d : ℕ) : ℝ)^5 / tax H d
  have hn0 (d : ℕ) := unitPrice_nonneg hz (avg_mono hf hm (q-n)) (n-d) R (S+H)
  have hc : 0 ≤ C := sum_nonneg fun d _ => div_nonneg (div_nonneg (hn0 d) (by positivity)) (tax_pos _ _).le
  refine BandBound.of_detail hmn.le _ (headLaw q V tails) ?_ ?_
  · refine (Window.compare hmn.le hn (headLaw q V tails) H V I hc ?_).trans
      (mul_le_mul_of_nonneg_left hcap hc)
    intro a hma han ξ hξ
    have hq (d : ℕ) (hdi : d ∈ I) : d ≤ q := by have := hd d hdi; omega
    let x := 3 ^ (q-a) * (ξ.val : ResidueGroup q)
    refine ⟨afterHead q H tails x, headLaw_group (goodHeads_subset _ _ _) hi hq tails
      (han.trans hn) ξ, ?_⟩
    refine sum_le_sum fun d hdi => ?_
    have h' : ‖afterHead q H tails x d‖ ≤ √(unitPrice z (waitAvg (q-n) F) (n-d) R (S+H) / ((m+1-d : ℕ) : ℝ)^5) :=
      afterHead_bound (by omega) (han.trans hn) (by have := hd d hdi; omega) hξ tails fun y hy =>
        Real.le_sqrt_of_sq_le (residue_bound hp hs hn hf hm hz hwidth (S+H) hma han hdi y hy)
    refine div_le_div_of_nonneg_right ?_ (tax_pos _ _).le
    exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (Real.sq_sqrt (div_nonneg (hn0 d) (by positivity)))
  · refine (markedLeaf_loss S hf (goodHeads_subset _ _ _)
      (fun w hw => by have := hd _ (hi w hw); omega)).trans ?_
    exact goodHeads_omitted_dyadic_le (by have := hs.large; omega) hs.width

#print axioms edge_width
#print axioms transform
#print axioms integrated
#print axioms band

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward
end