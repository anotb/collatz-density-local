module
public import D37OriginReset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
public import D37OriginTotal
public import D37RelayStep
public import D37RelayOpen

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Frost

/-! The predecessor inequalities certify every possible adaptive
increment date. No discretization of heights or histories is used. -/
def coeff : ℕ → ℕ × ℕ
  | 0 => (2904490000,0)
  | 1 => (3103089865,5437225209419)
  | 2 => (3323889279,13381160392404)
  | 3 => (3570721496,24301655886132)
  | 4 => (3848355586,38783468530575)
  | 5 => (4162800610,57563599768483)
  | 6 => (4521736680,81584209625075)
  | 7 => (4935139287,112069253742095)
  | 8 => (5416206136,150638254016187)
  | 9 => (5982772528,199480038586358)
  | 10 => (6659544653,261626881796541)
  | 11 => (7481760996,341403946756176)
  | _ => (8501474389,445200414956135)

def a (i : Fin 13) := (coeff i.val).1
def b (i : Fin 13) := (coeff i.val).2
def prev (i : Fin 13) : Fin 13 := ⟨i.val - 1,by omega⟩
def delta (i : Fin 13) := a i - 2635964375
def ratio (i : Fin 13) := 17*79485744000+16*delta i
def M : ℕ := 105231

theorem certified : ∀ i : Fin 13, 2904490000 ≤ a i ∧
    a i*M ≤ b i + 353873*1270000000 ∧
    (i ≠ 0 →
    (16*79485744000)*a i ≤ ratio i*a (prev i) ∧
    ratio i*b (prev i) + 16*delta i*763117679376000 + 12*79485744000*1270000000000
        ≤ (16*79485744000)*b i) := by decide +kernel

def c : ℝ := 55/1000
def κ : ℝ := 2287/10^6
def α : ℝ := 7524/10^6
def g : ℝ := 12/127-55/1000
def D : ℝ := 12/127*14233-742.656
def line (m : ℕ) (i : Fin 13) := ((a i:ℝ)*m-b i)/1270000000000

def peak (m : ℕ) : Fin 13 :=
  Classical.choose (exists_max_image univ (line m) univ_nonempty)

def β (m : ℕ) := line m (peak m)

theorem below (m : ℕ) (i : Fin 13) : line m i ≤ β m :=
  (Classical.choose_spec (exists_max_image univ (line m) univ_nonempty)).2 i (mem_univ _)

theorem initial (m : ℕ) : line m 0 = κ*m := by
  rw [line,show a 0=2904490000 from rfl,show b 0=0 from rfl]
  norm_num [κ]
  ring

theorem floor (m : ℕ) : κ*m ≤ β m := (initial m).symm.trans_le (below m _)

theorem zero : β 0 = 0 := by
  have h₁ := floor 0
  have h₂ : β 0 ≤ 0 := by
    simp only [β,line,Nat.cast_zero,mul_zero,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  norm_num at h₁
  exact le_antisymm h₂ h₁

theorem slope {u v : ℕ} (hu : u ≤ v) : β u - κ*u ≤ β v - κ*v := by
  let i := peak u
  have h : (2904490000:ℝ) ≤ a i := by exact_mod_cast (certified i).1
  have hv : (u:ℝ) ≤ v := by exact_mod_cast hu
  have ht := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv)
  have he := below v i
  change line u i - κ*u ≤ _
  unfold line at he ⊢
  unfold κ
  linarith only [he,ht]

theorem nondecreasing : Monotone β := by
  intro u v hu
  have h := slope hu
  have hv : (u:ℝ) ≤ v := by exact_mod_cast hu
  unfold κ at h
  linarith only [h,hv]

theorem last : 353872/1000 ≤ β M ∧ β M ≤ 353873/1000 := by
  constructor
  · refine le_trans ?_ (below M 12)
    rw [line,show a 12=8501474389 from rfl,show b 12=445200414956135 from rfl]
    norm_num [M]
  · have hu : (a (peak M):ℝ) * M ≤ b (peak M) + 353873*1270000000 := by
      exact_mod_cast (certified (peak M)).2.1
    unfold β line
    linarith only [hu]

theorem discard {x : ℝ} (h : β M + g*x ≤ D) : 55/1000*x + 8 ≤ β M := by
  unfold g D at h
  linarith only [h,last.1]

theorem handoff {m : ℕ} {x : ℝ} (hm : m ≤ M) (h : D ≤ β m + g*x) :
    6288 ≤ x := by
  unfold g D at h
  linarith only [h,last.2,nondecreasing hm]

private theorem algebra {a b c d m h y : ℝ}
    (h₁ : (16*79485744000)*a*m ≤ (17*79485744000+16*(a-2635964375))*c*m)
    (h₂ : (17*79485744000+16*(a-2635964375))*((c*m-d)/1270000000000) ≤
      (17*79485744000+16*(a-2635964375))*y)
    (h₃ : (a-2635964375)*(y+g*(1.58496*(21+h))) ≤ (a-2635964375)*D)
    (hv : (17*79485744000+16*(a-2635964375))*d + 16*(a-2635964375)*763117679376000 +
      12*79485744000*1270000000000 ≤ 16*79485744000*b) :
    16*((a*(m+h)-b)/1270000000000)-17*y-16*α*h ≤ -(1.585*55/1000)*h-12 := by
  unfold g D at h₃
  unfold α
  linarith only [hv,h₁,h₂,h₃]

private theorem delta_eq {n : ℕ} (h : 2635964375 ≤ n) :
    ((n-2635964375:ℕ):ℝ) = (n:ℝ)-2635964375 := by
  exact (Nat.cast_sub (R:=ℝ) h).trans (congrArg ((n:ℝ) - ·) (by norm_num))

private theorem certified_step {m h : ℕ} (i : Fin 13) (hi : i ≠ 0)
    (hh : β m + g * (1.58496*(21+(h:ℝ))) ≤ D) :
    16*line (m+h) i - 17*β m - 16*α*h ≤ -(1.585*55/1000)*h-12 := by
  obtain ⟨ha,_,hj⟩ := certified i
  obtain ⟨hr,hb⟩ := hj hi
  have hu : 2635964375 ≤ a i := le_trans (by decide : 2635964375 ≤ 2904490000) ha
  have ht : (16*79485744000:ℝ)*a i ≤ (ratio i:ℝ)*a (prev i) := by exact_mod_cast hr
  have hv : (ratio i:ℝ)*b (prev i) + 16*(delta i:ℝ)*763117679376000 +
      12*79485744000*1270000000000 ≤ (16*79485744000:ℝ)*b i := by exact_mod_cast hb
  have h₁ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) m)
  have h₂ := mul_le_mul_of_nonneg_left (below m (prev i)) (Nat.cast_nonneg (α:=ℝ) (ratio i))
  have h₃ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (delta i))
  have hδ : (delta i:ℝ)=(a i:ℝ)-2635964375 := delta_eq hu
  have hR : (ratio i:ℝ)=17*79485744000+16*((a i:ℝ)-2635964375) := by
    unfold ratio
    push_cast
    rw [hδ]
    norm_num
  rw [hR,hδ] at hv
  rw [hR] at h₁ h₂
  rw [hδ] at h₃
  rw [line,Nat.cast_add]
  exact algebra h₁ h₂ h₃ hv

/-- Either the full prefix retains the original cap, or the step admits
a 12-bit pointwise loss bound before summing over physical sites. -/
theorem split {m h : ℕ} (hh : β m + g * (1.58496*(21+(h:ℝ))) ≤ D) :
    (∀ j, j ≤ m+h → β j = κ*j) ∨
    16*β (m+h) - 17*β m - 16*α*h ≤ -(1.585*55/1000)*h-12 := by
  by_cases hi : peak (m+h) = 0
  · left
    intro j hj
    have h₁ : β (m+h) = κ*((m+h:ℕ):ℝ) := by rw [β,hi,initial]
    exact le_antisymm (by linarith only [slope hj,h₁]) (floor j)
  · exact Or.inr (certified_step _ hi hh)

#print axioms split
#print axioms discard
#print axioms handoff
end Frost

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open PhysicalProof

namespace Frost

/-! The .945 kernel uses the original .95 threshold distribution. The
dyadic phases are repriced in the new exponent at cost at most 1.14. -/

def base := Ray.gridScale * Ray.G 1
def stripRate := base * (d c₀-1) * 1.14

theorem base_low : 3.1692*10.2 ≤ base :=
  mul_le_mul (le_trans (by norm_num) first_factor) Ray.G_bounds.1
    (by norm_num) (by unfold Ray.gridScale;positivity)

theorem base_nn : 0 ≤ base := le_trans (by norm_num) base_low

theorem strip_nn : 0 ≤ stripRate := mul_nonneg
  (mul_nonneg base_nn (by linarith only [d₀_bounds.1])) (by norm_num)

theorem table_scale : ((3:ℝ)^c)^21 ≤ 1.123*Ray.gridScale := by
  have ht : (3:ℝ)^(21*(c-c₀)) ≤ 1.123 := by
    apply power_top 21 200 <;> norm_num [c,c₀]
  have he : ((3:ℝ)^(c-c₀))^21 ≤ 1.123 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),mul_comm]
    exact ht
  rw [show c=c-c₀+c₀ by ring,Real.rpow_add (by norm_num : (0:ℝ)<3),mul_pow]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem scaled (j : ℕ) :
    ((3:ℝ)^c)^(depth j) ≤ 1.123*Ray.gridScale*e (1.585*c*(j+1:ℕ)) :=
  (strip_scale (by norm_num [c] : 0 ≤ c) j).trans
    (mul_le_mul_of_nonneg_right table_scale (e_pos _).le)

theorem dyadic {T : Finset ℝ} (a : Ray.Phase T 2) (g : Ray.Grid T) :
    a.layer g c ≤ 1.01*Ray.unitCharge := by
  rw [← a.dyadic g,Ray.Phase.layer,Ray.Phase.layer,mul_sum]
  apply sum_le_sum
  intro i hi
  have ht : (i:ℝ) ≤ 2 := by exact_mod_cast (show i ≤ 2 from Nat.le_of_lt_succ (mem_range.mp hi))
  have h₀ : 1 ≤ a.s+2*i := by linarith only [a.lo,Nat.cast_nonneg (α:=ℝ) i]
  have h₁ : a.s+2*i ≤ 7 := by linarith only [a.hi,ht]
  have h₂ : (a.s+2*i)^(c-c₀) ≤ 1.01 := by
    refine le_trans (Real.rpow_le_rpow (zero_le_one.trans h₀) h₁
      (by norm_num [c,c₀] : 0 ≤ c-c₀)) ?_
    apply power_top 1 200 <;> norm_num [c,c₀]
  have hd : 0 ≤ g.cdf (a.s+2*i)-g.cdf ((a.s+2*i)/2) :=
    sub_nonneg.mpr (g.cdf_mono (by linarith only [h₀]))
  unfold Ray.strip
  rw [Nat.cast_ofNat,show c-1=c-c₀+(c₀-1) by ring,
    Real.rpow_add (zero_lt_one.trans_le h₀),mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (Ray.r_pos (zero_lt_one.trans_le h₀)).le hd)

theorem dyadic_rate :
    1.01*Ray.unitCharge ≤ (1-e (c-1))*(1.015*(Ray.G 1*(d c₀-1))) := by
  have hp : 0 ≤ Ray.G 1 := by linarith only [Ray.G_bounds.1]
  have hd : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  have ht : e c ≤ 1.039 := by unfold e c;apply power_top 11 200 <;> norm_num
  have he : e (c-1) ≤ 0.5195 := by
    rw [e,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
    change e c/2 ≤ _
    linarith only [ht]
  have h₀ : 1.01*(e c₀-1) ≤ (1-e (c-1))*1.015*(d c₀-1) := by
    linarith only [first_bounds.2.1,d₀_bounds.1,
      mul_nonneg (sub_nonneg.mpr he) hd]
  unfold Ray.unitCharge
  linarith only [mul_le_mul_of_nonneg_left h₀ hp]

theorem phase_mass {T : Finset ℝ} (g : Ray.Grid T)
    (a : ℕ → Ray.Phase T 2) (n : ℕ) :
    g.law.avg (Ray.mass g a c n) ≤ 1.015*(Ray.G 1*(d c₀-1)) := by
  let u := 1.015*(Ray.G 1*(d c₀-1))
  have hu : 0 ≤ u := mul_nonneg (by norm_num)
    (mul_nonneg (by linarith only [Ray.G_bounds.1]) (by linarith only [d₀_bounds.1]))
  have hr : 0 ≤ e (c-1) := (e_pos _).le
  have h (k : ℕ) : (∑ i ∈ range k, e (c-1)^i * ((1-e (c-1))*u)) +
      e (c-1)^k*u = u := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ];linarith only [ih]
  unfold Ray.mass
  rw [Ray.avg_sum]
  refine le_trans ?_ (le_trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr n) hu))
    (h n).le)
  apply sum_le_sum
  intro j _
  rw [Ray.avg_mul,Ray.Phase.expected]
  exact mul_le_mul_of_nonneg_left ((dyadic (a j) g).trans dyadic_rate) (pow_nonneg hr _)

theorem cover (g : Grid) {j : ℕ} (hj : j<8980) {V : ℕ → ℝ} (hv : ∀ x, 0 ≤ V x) :
    g.law.avg (fun i => ∑ x ∈ range roof,
      V (x%3^(depth j))*Ray.stripAt (depth j) 14233 x c (g.cut i)) ≤
      stripRate * e (1.585*c*(j+1:ℕ)) * Ray.normalizedMean (depth j) V := by
  have h := (Ray.actualCover g (depth_lt hj) (by decide)
    (by decide : 14233 ≤ 14234) hv roof c).bound (fun a => phase_mass g a _)
  have hμ : 0 ≤ Ray.normalizedMean (depth j) V :=
    sum_nonneg fun _ _ => div_nonneg (hv _) (by positivity)
  have hp : 0 ≤ Ray.G 1 := by linarith only [Ray.G_bounds.1]
  have hd : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  have he := e_pos (1.585*c*(j+1:ℕ))
  have hs : 0 ≤ Ray.gridScale := by unfold Ray.gridScale;positivity
  refine (h.trans (mul_le_mul_of_nonneg_right (scaled j) (by positivity))).trans ?_
  unfold stripRate base
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs hp) hd) he.le) hμ]

/-- Negative mass in the original exponent, before the small correction. -/
def correction (θ : ℝ) (x : ℕ) : ℝ :=
  if Odd x then Ray.block c₀ (Ray.D 21 0) 3 θ x else 0

def rawStart (V : ℕ → ℝ) (θ : ℝ) (x : ℕ) :=
  1.128*(V (x%3^21)*Ray.signedAt 21 x θ)-0.007*(V (x%3^21)*correction θ x)

def start (V : ℕ → ℝ) (θ : ℝ) (x : ℕ) :=
  if x<2^144 then rawStart V θ x else 0

def openingGain (μ : ℝ) :=
  μ*base*(1.128*(d c₀-1)-1.135*((3:ℝ)^c₀-1))-1.128*shift₀

theorem correction_nn {θ : ℝ} (ht : 1≤θ) (x : ℕ) : 0 ≤ correction θ x := by
  unfold correction
  split
  · exact Ray.block_pos (by decide) (zero_le_one.trans ht)
  · exact le_rfl

theorem correction_bound (g : Grid) (V : ℕ → ℝ) :
    g.law.avg (fun i => ∑ x ∈ range (2^144), V (x%3^21)*correction (g.cut i) x) ≤
      Ray.normalizedMean 21 V * base * ((3:ℝ)^c₀-1) := by
  let phase (a : ℕ) := Ray.select (by decide : 21 < 9002)
    (by decide : 0 < 14234) (k:=3) (Or.inr rfl) a 0
  let f (a i : ℕ) := V a * (Ray.gridScale/(3:ℝ)^21 * (phase a).realized g c₀ i)
  refine le_trans (g.law.mono (g:=fun i => ∑ a ∈ range (3^21), f a i) ?_) ?_
  · intro i hi
    unfold correction
    rw [← Ray.collect_neg]
    apply sum_le_sum
    intro a ha
    exact le_of_eq (congrArg (V a * ·) (Ray.negative_eq g hi (by decide) (by decide)
      (mem_range.mp ha) c₀ (by decide)))
  · rw [Ray.avg_sum,Ray.normalizedMean,sum_mul,sum_mul]
    apply sum_le_sum
    intro a _
    unfold f
    rw [Ray.avg_mul,Ray.avg_mul,Ray.Phase.expected,Ray.Phase.triadic]
    unfold base
    exact le_of_eq (by ring)

theorem start_bound (g : Grid) (V : ℕ → ℝ) (hv : ∀ x, 0 ≤ V x) (hu : ∀ x, V x≤1) :
    openingGain (Ray.normalizedMean 21 V) ≤
      g.law.avg (fun i => ∑ x ∈ range roof, start V (g.cut i) x) := by
  have hf (i : ℕ) : (∑ x ∈ range roof, start V (g.cut i) x) =
      1.128*Ray.lowSigned (2^144) V (g.cut i) -
        0.007*∑ x ∈ range (2^144), V (x%3^21)*correction (g.cut i) x := by
    rw [← sum_subset (f:=start V (g.cut i))
      (range_mono (show 2^144 ≤ roof from Nat.pow_le_pow_right (by decide)
        (by decide : 144≤14274))) (fun x _ hx => ite_eq_right (fun h => hx (mem_range.mpr h)))]
    rw [Ray.lowSigned,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x hx => ite_eq_left (mem_range.mp hx)
  simp only [hf]
  rw [Ray.avg_sub,Ray.avg_mul,Ray.avg_mul]
  have hs := Ray.actual_opening g (by decide) (by decide) hv hu
  rw [initialSignal,g.marker,show 2*c₀=1/10 by norm_num [c₀]] at hs
  have hc := correction_bound g V
  refine le_trans (le_of_eq ?_) (sub_le_sub
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤1.128))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤0.007)))
  unfold openingGain base Ray.gridScale
  ring

#print axioms cover
#print axioms start_bound
end Frost

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open PhysicalProof

namespace Frost

def fast (θ t u : ℝ) (y : ℕ) :=
  ∑ n ∈ earlyDates u, if backLow θ n y ∧ e t ≤ y then (y:ℝ)^(c-1) else 0

def short (θ : ℝ) (y : ℕ) :=
  ∑ j ∈ range 8980, fast θ (1.58496*(21+(j+1:ℕ))) (1.48*(j+1:ℕ)-177) y

def escaped (θ : ℝ) (y : ℕ) := fast θ 14233 13130 y

variable {θ t u : ℝ} {m n y : ℕ}

theorem fast_nn (θ t u : ℝ) (y : ℕ) : 0 ≤ fast θ t u y :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem short_nn (θ : ℝ) (y : ℕ) : 0 ≤ short θ y :=
  sum_nonneg fun _ _ => fast_nn _ _ _ _

theorem fast_ge (h : backLow θ n y) (hn : n<135920)
    (ha : (n:ℝ) ≤ u) (hy : e t ≤ y) : (y:ℝ)^(c-1) ≤ fast θ t u y := by
  have hi : n∈earlyDates u := mem_filter.mpr ⟨mem_range.mpr hn,ha⟩
  refine le_trans ?_ (single_le_sum (f:=fun m => if backLow θ m y ∧ e t ≤ y
    then (y:ℝ)^(c-1) else 0) (fun _ _ => by split <;> positivity) hi)
  rw [ite_eq_left (And.intro h hy)]

theorem fast_bound (w : Duration.Profile) (hθ : 1≤θ ∧ θ≤3) (ht : 0≤t) (u : ℝ) :
    (∑ y ∈ range roof, fast θ t u y) ≤ e (47+(0.53534-0.945)*t+0.437705*u) := by
  let S := fun n => (range roof).filter (fun y => backLow θ n y ∧ e t ≤ y)
  have H (n : ℕ) : Duration.History t 48 n (S n) := by
    refine ⟨fun y hy => (mem_filter.mp hy).2.1.1,
      fun y hy => (mem_filter.mp hy).2.1.2.1,
      fun y hy => (mem_filter.mp hy).2.2,
      fun y hy => (mem_filter.mp hy).2.1.above hθ,
      fun y hy => (mem_filter.mp hy).2.1.below hθ⟩
  have hb (n : ℕ) (hn : n∈earlyDates u) :
      (∑ y ∈ S n, (y:ℝ)^(c-1)) ≤ e (29+(0.53534-0.945)*t+0.437705*u) := by
    have h := w.estimate (c:=c) (r:=0) (H n) ht (by norm_num) le_rfl (by norm_num)
      (by norm_num [c])
    simp only [neg_zero,Real.rpow_zero,mul_one,sub_zero,show 1-c=(0.945:ℝ) by norm_num [c]] at h
    rw [show c-1=-(0.945:ℝ) by norm_num [c]]
    have hp : (48:ℝ) ≤ e 6 := by
      have h₀ := e_nat 6
      norm_num at h₀
      linarith only [h₀]
    refine h.trans ((mul_le_mul_of_nonneg_right hp (e_pos _).le).trans ?_)
    rw [← e_add]
    exact e_mono (by linarith only [(mem_filter.mp hn).2])
  have hc : ((earlyDates u).card:ℝ) ≤ e 18 := by
    have h : (earlyDates u).card ≤ 2^18 :=
      (card_le_card (filter_subset _ (range 135920))).trans (by rw [card_range];decide)
    rw [show (18:ℝ)=(↑(18:ℕ):ℝ) by norm_num,e_nat]
    exact_mod_cast h
  unfold fast
  rw [sum_comm]
  simp only [← sum_filter]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (e_pos _).le).trans_eq ?_
  rw [← e_add]
  congr 1
  ring

theorem short_bound (w : Duration.Profile) (hθ : 1≤θ ∧ θ≤3) :
    (∑ y ∈ range roof, short θ y) + (∑ y ∈ range roof, escaped θ y) ≤ 1/10^9 := by
  have h₀ : (∑ y ∈ range roof, escaped θ y) ≤ ((2:ℝ)^36)⁻¹ :=
    (fast_bound w hθ (by norm_num : (0:ℝ)≤14233) _).trans (e_down 36 (by norm_num))
  have h₁ : (∑ y ∈ range roof, short θ y) ≤
      ∑ _ ∈ range 8980, ((2:ℝ)^44)⁻¹ := by
    unfold short
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    refine (fast_bound w hθ (by positivity) _).trans (e_down 44 ?_)
    norm_num
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  refine (add_le_add h₁ h₀).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  norm_num

/-- One progression in the low-drop estimate. The actual first residue
does not cost an extra term, since the stated floor is one full period. -/
theorem progression {S : Finset ℕ} {Q r : ℕ} {L : ℝ} (hQ : 0<Q) (hL : 0≤L)
    (h : ∀ x ∈ S, Q ≤ x ∧ (x:ℝ)≤L ∧ x%Q=r) :
    (∑ x ∈ S, (x:ℝ)^(c-1)) ≤ (L^c/c)/Q := by
  let f := fun x : ℕ => x/Q
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hf : Set.InjOn f S := by
    intro x hx y hy he
    change x/Q=y/Q at he
    have hx' := Nat.mod_add_div x Q
    rw [(h x hx).2.2,he,← (h y hy).2.2,Nat.mod_add_div] at hx'
    exact hx'.symm
  have hlo (x : ℕ) (hx : x∈S) : 0 < f x :=
    (Nat.le_div_iff_mul_le hQ).mpr (by change 1*Q≤x;rw [one_mul];exact (h x hx).1)
  have hup (x : ℕ) : (f x:ℝ)*Q ≤ x := by
    exact_mod_cast (Nat.div_mul_le_self x Q)
  have h₁ : (∑ m ∈ S.image f, (m:ℝ)^c/m) ≤ (L/Q)^c/c := by
    apply shell_sum (by norm_num [c]) (by norm_num [c]) (by positivity)
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact ⟨hlo _ hx,(le_div_iff₀ hq).mpr ((hup x).trans (h x hx).2.1)⟩
  rw [sum_image hf] at h₁
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h₁
    (by positivity : 0≤(Q:ℝ)^(c-1))).trans_eq ?_)
  · rw [sum_mul]
    apply sum_le_sum
    intro x hx
    have hx₀ : 0<(f x:ℝ) := by exact_mod_cast hlo _ hx
    rw [← Real.rpow_sub_one hx₀.ne',← Real.mul_rpow hx₀.le hq.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hup x) (by norm_num [c])
  · rw [Real.div_rpow hL hq.le,Real.rpow_sub_one hq.ne']
    have hp : 0<c := by norm_num [c]
    field_simp

def dropped (V : ℕ → ℝ) (x : ℕ) :=
  if 3^21≤x ∧ β M+g*bits x≤D then e (-β M)*V (x%3^21)*(x:ℝ)^(c-1) else 0

theorem drop_nn {V : ℕ → ℝ} (hv : ∀ x, 0≤V x) (x : ℕ) : 0≤dropped V x := by
  rw [dropped]
  split
  · exact mul_nonneg (mul_nonneg (e_pos _).le (hv _)) (by positivity)
  · exact le_rfl

theorem drop_bound (V : ℕ → ℝ) (hv : ∀ x, 0≤V x) :
    (∑ x ∈ range roof, dropped V x) ≤ 20*Ray.normalizedMean 21 V/2^8 := by
  let S := (range roof).filter (fun x => 3^21≤x ∧ β M+g*bits x≤D)
  let L := e ((β M-8)/c)
  have hc : 0<c := by norm_num [c]
  have hL : 0≤L := (e_pos _).le
  have he : e (-β M) * L^c = ((2:ℝ)^8)⁻¹ := by
    unfold L
    have h : (e ((β M-8)/c))^c = e (β M-8) := by
      rw [e,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),div_mul_cancel₀ _ hc.ne']
      rfl
    rw [h,← e_add,show -β M+(β M-8) = -((8:ℕ):ℝ) by push_cast;ring,e_neg,e_nat]
  have hh (x : ℕ) (hx : x ∈ S) : 3^21 ≤ x ∧ (x:ℝ) ≤ L := by
    obtain ⟨hl,hu⟩ := (mem_filter.mp hx).2
    have hp : 0 < x := (by positivity : 0 < (3:ℕ)^21).trans_le hl
    refine ⟨hl,(e_bits hp).symm.trans_le (e_mono ((le_div_iff₀ hc).mpr ?_))⟩
    have hd := discard hu
    unfold c
    linarith only [hd]
  unfold dropped
  rw [← sum_filter]
  change (∑ x ∈ S, e (-β M)*V (x%3^21)*(x:ℝ)^(c-1)) ≤ _
  rw [← sum_fiberwise_of_maps_to (t:=range (3^21)) (g:=fun x => x%3^21)
    (fun x _ => mem_range.mpr (Nat.mod_lt x (by positivity))),Ray.normalizedMean,
    mul_sum,sum_div]
  apply sum_le_sum
  intro r _
  have hb := progression (S:=S.filter (fun x => x%3^21 = r)) (r:=r) (Q:=3^21)
    (by positivity) hL (fun x hx => ⟨(hh x (mem_filter.mp hx).1).1,
      (hh x (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb
    (mul_nonneg (e_pos (-β M)).le (hv r))).trans ?_)
  · rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2])
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    have hnn := hv r
    calc
      _ = ((2:ℝ)^8)⁻¹ / c * (V r / 3^21) := by rw [← he];ring
      _ ≤ _ := by unfold c;linarith only [hnn]

#print axioms short_bound
#print axioms drop_bound
end Frost

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open PhysicalProof
namespace Kernel
variable (k : Kernel)

def ice_limit20 (m : ℕ) := e (k.κ*m-Frost.β m)
def ice_fund20 (m n x : ℕ) :=
  e (-(k.κ*m))*k.flex k.ice_limit20 (n+1) m x 0 (k.ice_limit20 m)

theorem ice_limit20_pos (m : ℕ) : 0 < k.ice_limit20 m := e_pos _

theorem ice_fund20_cap (p : k.Rule) (m n x : ℕ) :
    0 ≤ k.ice_fund20 m n x ∧ k.ice_fund20 m n x ≤ e (-Frost.β m)*k.value x 0 := by
  have h := p.flex_cap k.ice_limit20 k.ice_limit20_pos (n+1) m x (by decide : 0≤11) (k.ice_limit20_pos m).le
  refine ⟨mul_nonneg (e_pos _).le h.1, (mul_le_mul_of_nonneg_left h.2 (e_pos _).le).trans_eq ?_⟩
  rw [mul_comm (k.value x 0),← mul_assoc,ice_limit20,← e_add]
  ring_nf

theorem ice_fund20_zero (p : k.Rule) (m x : ℕ) :
    k.ice_fund20 m 0 x = e (-Frost.β m)*k.value x 0 := by
  rw [ice_fund20,p.flex_one k.ice_limit20 m x (by decide : 0≤11),min_self,
    mul_comm (k.value x 0),← mul_assoc,ice_limit20,← e_add]
  ring_nf

theorem ice_fund20_anti (p : k.Rule) (m x : ℕ) : Antitone (fun n => k.ice_fund20 m n x) :=
  antitone_nat_of_succ_le fun j => mul_le_mul_of_nonneg_left
    (k.flex_time p k.ice_limit20 k.ice_limit20_pos (j+1) m x (by decide) (k.ice_limit20_pos m).le)
    (e_pos _).le


def ice_late20 (j : ℕ) := e (178*Frost.κ-1.48*Frost.κ*(j+1:ℕ))
def ice_lines20 (θ : ℝ) (x : ℕ) :=
  ∑ j ∈ range 8980, ice_late20 j*k.layer 0 j Frost.c θ x

def ice_baseline (θ : ℝ) (x : ℕ) := k.ice_lines20 θ x + Frost.short θ x + Frost.escaped θ x

theorem ice_baseline_nn {θ : ℝ} (ht : 1 ≤ θ) (x : ℕ) : 0 ≤ k.ice_baseline θ x :=
  add_nonneg (add_nonneg (sum_nonneg fun j _ =>
    mul_nonneg (e_pos _).le (k.layer_nn _ ht (by decide) _ _)) (Frost.short_nn _ _))
    (Frost.fast_nn _ _ _ _)

namespace Rule
variable {k : Kernel} (p : Rule k)

def ice_scale20 (j : ℕ) := e (-(1.585*Frost.c)*(j+1:ℕ)-12)/44
def ice_marked20 (j : ℕ) (θ : ℝ) (x : ℕ) := ice_scale20 j *
    (p.weighted (j+1) (x%3^(depth j))*Ray.stripAt (depth j) 14233 x Frost.c θ)
def ice_bill20 (θ : ℝ) (x : ℕ) := ∑ j ∈ range 8980, p.ice_marked20 j θ x

theorem ice_scale20_nn (j : ℕ) : 0 ≤ ice_scale20 j := div_nonneg (e_pos _).le (by norm_num)
theorem ice_marked20_nn (j : ℕ) {θ : ℝ} (ht : 1≤θ) (x : ℕ) : 0 ≤ p.ice_marked20 j θ x :=
  mul_nonneg (ice_scale20_nn j) (mul_nonneg (p.weighted_nn _ _)
    (Ray.strip_nn _ _ _ (zero_le_one.trans ht)))
theorem ice_bill20_nn {θ : ℝ} (ht : 1≤θ) (x : ℕ) : 0 ≤ p.ice_bill20 θ x :=
  sum_nonneg fun _ _ => p.ice_marked20_nn _ ht x

private theorem ice_e_pow20 (a : ℝ) (n : ℕ) : e a^n = e (a*n) :=
  (Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2) a n).symm

theorem ice_carry20 (m n : ℕ) :
    e (-(k.κ*m)) * k.ice_limit20 m^17 / (p.growth^n * k.ice_limit20 (m+n)^16) =
    e (16*Frost.β (m+n)-17*Frost.β m-16*p.α*n) := by
  rw [ice_limit20,ice_limit20,growth,s,ice_e_pow20,ice_e_pow20,ice_e_pow20,← e_add,← e_add,div_eq_mul_inv,
    ← e_neg,← e_add]
  congr 1
  push_cast
  ring

theorem ice_margin20 (ha : p.α=Frost.α) (m n x : ℕ) :
    k.ice_fund20 m n x - k.ice_fund20 m (n+1) x ≤
      e (16*Frost.β (m+(n+1))-17*Frost.β m-16*Frost.α*(n+1:ℕ)) / 44 * p.weighted (n+1) x := by
  rw [ice_fund20,ice_fund20,← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (p.flex_loss k.ice_limit20 k.ice_limit20_pos (n+1) m x (by decide) (k.ice_limit20_pos m).le)
    (e_pos _).le).trans_eq ?_
  rw [← ha,← p.ice_carry20,weighted]
  ring

theorem ice_increment20 (ha : p.α=Frost.α) (hk : k.κ=Frost.κ) (m j x : ℕ)
    (hh : Frost.β m + Frost.g * (1.58496*(21+(j+1:ℕ))) ≤ Frost.D) :
    k.ice_fund20 m j x - k.ice_fund20 m (j+1) x ≤
      e (-(k.κ*m))*k.drop j x 0 + ice_scale20 j * p.weighted (j+1) x := by
  rcases Frost.split hh with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (ice_scale20_nn j) (p.weighted_nn (j+1) x)))
    have hw (i : ℕ) (hi : i ≤ m+(j+1)) : k.ice_limit20 i=1 := by
      rw [ice_limit20,h i hi,hk,sub_self,e,Real.rpow_zero]
    rw [ice_fund20,ice_fund20,p.flex_flat k.ice_limit20 j m x (by decide : 0≤11) (fun i _ hi =>
      hw i (by omega)),p.flex_flat k.ice_limit20 (j+1) m x (by decide : 0≤11)
      (fun i _ hi => hw i hi),hw m (by omega),← mul_sub]
    exact le_rfl
  · refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (e_pos _).le (k.drop_bounds j x (by decide : 0≤11)).1))
    refine (p.ice_margin20 ha m j x).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (e_mono ?_) (by norm_num)) (p.weighted_nn _ _))
    unfold Frost.c
    linarith only [h]


def ice_insert20 (j : ℕ) (θ : ℝ) (y : ℕ) :=
  ice_late20 j*k.layer 0 j Frost.c θ y +
  Frost.fast θ (1.58496*(21+(j+1:ℕ))) (1.48*(j+1:ℕ)-177) y + p.ice_marked20 j θ y

theorem ice_insert20_nn (j : ℕ) {θ : ℝ} (ht : 1≤θ) (y : ℕ) : 0 ≤ p.ice_insert20 j θ y :=
  add_nonneg (add_nonneg (mul_nonneg (e_pos _).le (k.layer_nn _ ht (by decide) _ _))
    (Frost.fast_nn _ _ _ _)) (p.ice_marked20_nn j ht y)

variable {θ : ℝ} {m j y : ℕ}

theorem ice_price20_at (hm : p.fits) (ha : p.α=Frost.α) (hk : k.κ=Frost.κ)
    (ht : 1 ≤ θ) (h : backLow θ (m+1) y) (hy : y < top)
    (hn : m < Frost.M)
    (hl : Frost.β m + Frost.g * bits y ≤ Frost.D)
    (hinc : Ray.Incident (depth j) y θ) :
    (y:ℝ)^(Frost.c-1)*(k.ice_fund20 m j y-k.ice_fund20 m (j+1) y) ≤ p.ice_insert20 j θ y := by
  have hy' : 0 < y := h.1.pos
  have hu := trit_height θ ht j y hinc
  have ht' : 1.58496*(21+(j+1:ℕ)) ≤ bits y := by
    by_contra! hh
    have he : e (bits y) < e (1.58496*(21+(j+1:ℕ))) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hh
    rw [e_bits hy'] at he
    exact (not_lt_of_ge hu) he
  have hr := (add_le_add_right (mul_le_mul_of_nonneg_left ht'
    (by norm_num [Frost.g] : 0 ≤ Frost.g)) (Frost.β m)).trans hl
  refine (mul_le_mul_of_nonneg_left (p.ice_increment20 ha hk m j y hr) (by positivity)).trans ?_
  rw [mul_add,ice_insert20,ice_marked20,p.weight_at hm,Ray.charge_strip hy ht hinc]
  refine add_le_add ?_ (le_of_eq (by ring))
  by_cases hd : (↑(m+1:ℕ):ℝ) ≤ 1.48*(j+1:ℕ)-177
  · have hn' : m+1 < 135920 := by unfold Frost.M at hn;omega
    refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (e_pos _).le (k.layer_nn Frost.c ht (by decide : 0≤11) j y)))
    refine le_trans ?_ (Frost.fast_ge h hn' hd hu)
    have he : e (-(k.κ*m)) ≤ 1 := by
      rw [hk]
      have hκ : 0 ≤ Frost.κ := by norm_num [Frost.κ]
      exact (e_mono (neg_nonpos.mpr (mul_nonneg hκ (Nat.cast_nonneg m)))).trans_eq
        (by simp [e])
    have hb := k.drop_bounds j y (by decide : 0≤11)
    have hf := (mul_le_of_le_one_left hb.1 he).trans hb.2
    exact mul_le_of_le_one_right (by positivity) hf
  · refine le_trans ?_ (le_add_of_nonneg_right (Frost.fast_nn _ _ _ _))
    have he : e (-(k.κ*m)) ≤ ice_late20 j := by
      apply e_mono
      rw [hk]
      unfold Frost.κ
      push_cast at hd ⊢
      linarith only [hd]
    rw [layer,p.common_value hm j y (by decide : 0≤11),Ray.charge_strip hy ht hinc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he
      (mul_nonneg (k.drop_bounds j y (by decide : 0≤11)).1 (by positivity)))
    ring

theorem ice_tick20 (hm : p.fits) (ha : p.α=Frost.α) (hk : k.κ=Frost.κ)
    (ht : 1 ≤ θ) (h : backLow θ (m+1) y) (hy : y < top) (hx : collatzAccel y < top)
    (hn : m < Frost.M)
    (hl : Frost.β m + Frost.g * bits y ≤ Frost.D) :
    (y:ℝ)^(Frost.c-1)*k.ice_fund20 m (left θ (collatzAccel y)) y ≤
      (y:ℝ)^(Frost.c-1)*k.ice_fund20 m (horizon θ y) y + (k.ice_baseline θ y + p.ice_bill20 θ y) := by
  have h₁ (n : ℕ) (hh : n ≤ horizon θ y) :
      (y:ℝ)^(Frost.c-1)*k.ice_fund20 m (left θ (collatzAccel y)) y ≤
      (y:ℝ)^(Frost.c-1)*k.ice_fund20 m n y + ∑ j ∈ range n, p.ice_insert20 j θ y := by
    induction n with
    | zero =>
      rw [sum_range_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (k.ice_fund20_anti p m y (Nat.zero_le (left θ (collatzAccel y)))) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    | succ n ih =>
      by_cases h' : left θ (collatzAccel y) ≤ n
      · have he := p.ice_price20_at hm ha hk ht h hy hn hl (difference_incident ht hy hx h' hh)
        rw [sum_range_succ]
        linarith only [ih (by omega),he]
      · exact (mul_le_mul_of_nonneg_left
          (k.ice_fund20_anti p m y (show n+1 ≤ left θ (collatzAccel y) by omega))
          (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) y) (Frost.c-1))).trans (le_add_of_nonneg_right
            (sum_nonneg (fun j _ => p.ice_insert20_nn j ht y)))
  refine (h₁ _ le_rfl).trans (add_le_add le_rfl ?_)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (horizon_bound θ y))
    (fun j _ _ => p.ice_insert20_nn j ht y)).trans ?_
  simp only [ice_insert20,sum_add_distrib,ice_baseline,Frost.short,ice_lines20,ice_bill20]
  exact add_le_add (le_add_of_nonneg_right (Frost.fast_nn θ 14233 13130 y)) le_rfl


theorem ice_charge20 (G : Grid) (hm : p.fits) (j : ℕ) (hj : j<8980) :
    G.law.avg (fun i => ∑ x ∈ range roof, p.ice_marked20 j (G.cut i) x) ≤
      Frost.stripRate * p.μ 0 / (44*2^12) := by
  have h := Frost.cover G hj (p.weighted_nn (j+1))
  have he := e_pos (1.585*Frost.c*(j+1:ℕ))
  have h₀ := h.trans (mul_le_mul_of_nonneg_left (p.common_weight hm j)
    (mul_nonneg Frost.strip_nn he.le))
  simp only [ice_marked20,← mul_sum]
  rw [Ray.avg_mul]
  refine (mul_le_mul_of_nonneg_left h₀ (ice_scale20_nn j)).trans_eq ?_
  have h₁ : e (-(1.585*Frost.c)*(j+1:ℕ)-12)*e (1.585*Frost.c*(j+1:ℕ)) =
      ((2:ℝ)^12)⁻¹ := by
    rw [← e_add,show -(1.585*Frost.c)*(↑(j+1:ℕ):ℝ)-12+1.585*Frost.c*(j+1:ℕ) =
      -((12:ℕ):ℝ) by push_cast;ring,e_neg,e_nat]
  unfold ice_scale20
  rw [div_eq_mul_inv _ (44*_),mul_inv,← h₁]
  ring

theorem ice_price20 (G : Grid) (hm : p.fits) :
    G.law.avg (fun i => ∑ x ∈ range roof, p.ice_bill20 (G.cut i) x) ≤
      8980 * (Frost.stripRate * p.μ 0 / (44*2^12)) := by
  have hf (i : ℕ) : (∑ x ∈ range roof, p.ice_bill20 (G.cut i) x) =
      ∑ j ∈ range 8980, ∑ x ∈ range roof, p.ice_marked20 j (G.cut i) x := sum_comm
  simp only [hf]
  rw [Ray.avg_sum]
  refine (sum_le_sum (fun j hj => p.ice_charge20 G hm j (mem_range.mp hj))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

theorem ice_price_lines (G : Grid) (hm : p.fits) (ha : p.α=Frost.α)
    (hk : k.κ=Frost.κ) :
    G.law.avg (fun i => ∑ x ∈ range roof, k.ice_lines20 (G.cut i) x) ≤
      Frost.stripRate * e (178*Frost.κ) * (p.μ 0/17) := by
  have h (j : ℕ) (hj : j<8980) :
      G.law.avg (fun i => ∑ x ∈ range roof, ice_late20 j*k.layer 0 j Frost.c (G.cut i) x)
      ≤ Frost.stripRate * e (178*Frost.κ) * (e (p.s*(j+1:ℕ))*p.δ j 0) := by
    have h₀ := Frost.cover G hj (V:=fun x => k.drop j x 0)
      (fun x => (k.drop_bounds j x (by decide)).1)
    rw [p.common_drop hm j (by decide)] at h₀
    simp only [← mul_sum]
    rw [Ray.avg_mul]
    refine (mul_le_mul_of_nonneg_left h₀ (e_pos (178*Frost.κ-1.48*Frost.κ*(j+1:ℕ))).le).trans ?_
    have he : e (178*Frost.κ-1.48*Frost.κ*(j+1:ℕ))*e (1.585*Frost.c*(j+1:ℕ)) ≤
        e (178*Frost.κ)*e (p.s*(j+1:ℕ)) := by
      rw [← e_add,← e_add]
      apply e_mono
      rw [s,ha,hk]
      unfold Frost.κ Frost.α Frost.c
      linarith only [Nat.cast_nonneg (α:=ℝ) (j+1)]
    linarith only [mul_le_mul_of_nonneg_right he
      (mul_nonneg Frost.strip_nn (p.δ_nn j (by decide : 0≤11)))]
  have hf (i : ℕ) : (∑ x ∈ range roof, k.ice_lines20 (G.cut i) x) = ∑ j ∈ range 8980,
      ∑ x ∈ range roof, ice_late20 j * k.layer 0 j Frost.c (G.cut i) x := sum_comm
  simp only [hf]
  rw [Ray.avg_sum]
  refine (sum_le_sum (fun j hj => h j (mem_range.mp hj))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (p.record_bound 8980 (by decide))
    (mul_nonneg Frost.strip_nn (e_pos _).le)

#print axioms ice_tick20
#print axioms ice_price20
#print axioms ice_price_lines
end Rule
end Kernel

namespace Frost
variable {k : Kernel} (p : k.Rule)

def totalFee (μ : ℝ) := stripRate*e (178*κ)*(μ/17) + 1/10^9 +
    8980 * (stripRate * μ / (44*2^12)) + 20*μ/2^8

theorem arithmetic (μ : ℝ) (hμ : 0.000900 ≤ μ) :
    0.000150 + totalFee μ ≤ openingGain μ := by
  have he : e (178*κ) ≤ 1.327 := by
    unfold e
    apply power_top 51 125 <;> norm_num [κ]
  have hd : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  have hn : 0 ≤ μ := le_trans (by norm_num) hμ
  have hp := mul_nonneg hn base_nn
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul he (sub_le_sub_right d₀_bounds.2 1) hd (by norm_num)) hp
  have h₂ := mul_le_mul_of_nonneg_left d₀_bounds.1 hp
  have h₃ := mul_le_mul_of_nonneg_left first_bounds.2.2.2.1 hp
  have h₄ := mul_le_mul_of_nonneg_left d₀_bounds.2 hp
  have h₅ := mul_le_mul_of_nonneg_left base_low hn
  unfold totalFee stripRate openingGain
  linarith only [h₁,h₂,h₃,h₄,h₅,hμ,shift_small]

def sites (k : Kernel) (x : ℕ) := k.value x 0
def invoice (θ : ℝ) (x : ℕ) :=
  k.ice_baseline θ x+p.ice_bill20 θ x+dropped (sites k) x

theorem invoice_nn {θ : ℝ} (ht : 1≤θ) (x : ℕ) : 0 ≤ invoice p θ x :=
  add_nonneg (add_nonneg (k.ice_baseline_nn ht x) (p.ice_bill20_nn ht x))
    (drop_nn (fun z => k.value_nonneg z (by decide)) x)

theorem mean_eq (hm : p.fits) :
    Ray.normalizedMean 21 (sites k) = p.μ 0 := by
  obtain ⟨m,he⟩ := hm
  have hp : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at he
    exact (by positivity : (3:ℕ)^21≠0) he
  rw [Kernel.real_mean,he]
  exact Kernel.avg_replicate m hp (fun x d => p.periodic x 0 d (by decide))

theorem site_mod (hm : p.fits) (x : ℕ) : sites k (x%3^21) = k.value x 0 := by
  obtain ⟨m,he⟩ := hm
  have hp : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at he
    exact (by positivity : (3:ℕ)^21≠0) he
  rw [he]
  exact Kernel.spatial (f:=sites k) m hp (fun y d => p.periodic y 0 d (by decide)) x

theorem accounts (G : Grid) (v : Duration.Profile) (hm : p.fits) (ha : p.α=α)
    (hk : k.κ=κ) :
    G.law.avg (fun i => ∑ x ∈ range roof, invoice p (G.cut i) x) ≤ totalFee (p.μ 0) := by
  have h₁ := G.law.uniform _ _ (fun i hi => short_bound v (G.support i hi))
  have h₂ := drop_bound (sites k) (fun x => k.value_nonneg x (by decide))
  rw [mean_eq p hm] at h₂
  rw [G.law.add] at h₁
  simp only [invoice,Kernel.ice_baseline,sum_add_distrib]
  rw [G.law.add,G.law.add,G.law.add,G.law.add,G.law.const]
  unfold totalFee
  linarith only [p.ice_price_lines G hm ha hk,p.ice_price20 G hm,h₁,h₂]

theorem positive (G : Grid) (v : Duration.Profile) (hm : p.fits) (ha : p.α=α)
    (hk : k.κ=κ) (hμ : 0.000900 ≤ p.μ 0) :
    0.000150 + G.law.avg (fun i => ∑ x ∈ range roof, invoice p (G.cut i) x) ≤
      G.law.avg (fun i => ∑ x ∈ range roof, start (sites k) (G.cut i) x) := by
  refine (add_le_add le_rfl (accounts p G v hm ha hk)).trans ((arithmetic _ hμ).trans ?_)
  rw [← mean_eq p hm]
  exact start_bound G _ (fun x => k.value_nonneg x (by decide)) (fun x => k.value_le x (by decide))

#print axioms arithmetic
#print axioms positive
end Frost

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Frost

/-- A source above the threshold knows its first low contact and its
own entire forward prefix below the threshold. -/
def Desc (x n : ℕ) : Prop := collatzAccel^[n] x < 3^23 ∧
  ∀ j : ℕ, 0<j → j≤n → collatzAccel^[j] x < top

def Small : Prop := ∀ z : ℕ, Odd z → z<3^23 → ∃ i ≤ 4904, collatzAccel^[i] z=1

structure Terminal (y : ℕ) : Prop where
  odd : Odd y
  unit : y%3 ≠ 0
  high : top≤y
  roof_lt : y<roof
  done : ∃ n≤124390, Desc y n

def sources := (range roof).filter Terminal

variable {x y m n : ℕ} {θ : ℝ}

theorem source_iff : y ∈ sources ↔ Terminal y :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.roof_lt,h⟩⟩

theorem Terminal.clocks (t : Terminal y) (h : Small) :
    (∃ j≤135920, collatzAccel^[j] y = 1) ∧
    ∀ i : ℕ, 0 < i → collatzAccel^[i] y < top := by
  obtain ⟨r,hr,hx,ha⟩ := t.done
  have ho := odd_iter t.odd r
  obtain ⟨n,hn,he⟩ := h _ ho hx
  have low : Low := by
    intro z hz hu
    obtain ⟨j,hj,hj'⟩ := h _ hz hu
    exact ⟨j,by omega,hj'⟩
  constructor
  · exact ⟨n+r,by omega,by rw [Function.iterate_add_apply,he]⟩
  · intro i hi
    rcases le_total i r with h'|h'
    · exact ha i hi h'
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h'
      rw [add_comm,Function.iterate_add_apply]
      exact low_last ho hx low s

theorem Desc.next (h : Desc x n) (hx : x<top) (he : collatzAccel y=x) :
    Desc y (n+1) := by
  refine ⟨by rw [Function.iterate_succ_apply,he];exact h.1,?_⟩
  intro j hj hj'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Function.iterate_succ_apply,he]
  cases j with
  | zero => exact hx
  | succ j => exact h.2 _ (by omega) (by omega)

theorem Desc.sibling (h : Desc x n) (hn : 0<n) (he : collatzAccel y=collatzAccel x) :
    Desc y n := by
  have equal (j : ℕ) (hj : 0<j) : collatzAccel^[j] y=collatzAccel^[j] x := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,he]
  exact ⟨(equal n hn).trans_lt h.1,fun j hj hj' => (equal j hj).trans_lt (h.2 j hj hj')⟩

def Go (θ : ℝ) (m y : ℕ) : Prop :=
  inside θ y ∧ m<M ∧ β m+g*bits y<D

def Link (y : ℕ) : Prop := Odd y ∧ y%3≠0 ∧ Ray.valuation y≤42

/-- m counts the funded moves since the signed low entrance. A ready
site may be immediately absorbed at any one of the three boundaries. -/
inductive Ready (θ : ℝ) : ℕ → ℕ → Prop where
  | begin {y : ℕ} (size : y<2^144) (prior : (collatzAccel y:ℝ)<lowMark θ)
      (o : Odd y) (u : y%3≠0) : Ready θ 0 y
  | edge {m y : ℕ} (prior : Ready θ m (collatzAccel y))
      (inside : Go θ m (collatzAccel y)) (ok : Link y) : Ready θ (m+1) y

theorem Ready.odd (r : Ready θ m y) : Odd y := by
  cases r with
  | begin _ _ h _ => exact h
  | edge _ _ h => exact h.1

theorem Ready.unit (r : Ready θ m y) : y%3 ≠ 0 := by
  cases r with
  | begin _ _ _ h => exact h
  | edge _ _ h => exact h.2.1

theorem Ready.date (r : Ready θ m y) : m≤M := by
  cases r with
  | begin => exact Nat.zero_le _
  | edge _ h _ => exact h.2.1

theorem Ready.unique (r : Ready θ m y) (s : Ready θ n y) : m=n := by
  induction r generalizing n with
  | begin _ hp _ _ =>
    cases s with
    | begin => rfl
    | edge _ h _ => exact ((not_lt_of_ge h.1.1) hp).elim
  | edge _ hg _ ih =>
    cases s with
    | begin _ hp _ _ => exact ((not_lt_of_ge hg.1.1) hp).elim
    | edge p _ _ => exact congrArg Nat.succ (ih p)

def slot (θ : ℝ) (y : ℕ) := if h : ∃ m, Ready θ m y then Classical.choose h else 0

theorem Ready.slot_eq (r : Ready θ m y) : slot θ y=m := by
  rw [slot,dite_eq_left (show ∃ n, Ready θ n y from ⟨m,r⟩)]
  exact (Classical.choose_spec (show ∃ n, Ready θ n y from ⟨m,r⟩)).unique r

theorem Ready.history (r : Ready θ m y) (hl : lowMark θ≤y) : backLow θ (m+1) y := by
  induction r with
  | begin _ hp ho hu =>
    refine ⟨ho,hu,?_,hp⟩
    intro j hj
    have he : j=0 := by omega
    subst j
    exact hl
  | edge _ hg he ih =>
    have hb := ih hg.1.1
    refine ⟨he.1,he.2.1,?_,hb.2.2.2⟩
    intro j hj
    cases j with
    | zero => exact hl
    | succ j => exact hb.2.2.1 j (by omega)

theorem Ready.desc (r : Ready θ m y) (ht : 1≤θ ∧ θ≤3) : Desc y (m+1) := by
  induction r with
  | @begin y _ hp _ _ =>
    have he : Desc (collatzAccel y) 0 := by
      refine ⟨?_,fun _ h h' => by omega⟩
      exact_mod_cast hp.trans_le (lowMark_bounds ht).2
    exact he.next (he.1.trans low_top) rfl
  | edge _ hg _ ih => exact ih.next hg.1.2 rfl

theorem Link.small (h : Link y) (hx : collatzAccel y<top) : y<roof :=
  edge_size (n:=0) ⟨h.1,h.2.1,h.2.2,by intro;omega⟩ hx

theorem Ready.roof_lt (r : Ready θ m y) : y<roof := by
  cases r with
  | begin h _ _ _ =>
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 144 ≤ 14274))
  | edge _ hg he => exact he.small hg.1.2

theorem Ready.parent (r : Ready θ m y) (ht : 1≤θ ∧ θ≤3) :
    collatzAccel y<top := by
  cases r with
  | @begin y _ hp _ _ =>
    have h : collatzAccel y<3^23 := by exact_mod_cast hp.trans_le (lowMark_bounds ht).2
    exact h.trans low_top
  | edge _ hg _ => exact hg.1.2

def Active (θ : ℝ) (x : ℕ) : Prop := Ready θ (slot θ x) x ∧ Go θ (slot θ x) x

def Root (θ : ℝ) (x : ℕ) : Prop :=
    Ready θ (slot θ x) x ∧ inside θ x ∧ D ≤ β (slot θ x)+g*bits x

def Direct (θ : ℝ) (x : ℕ) : Prop := Ready θ (slot θ x) x ∧ top ≤ x

theorem Root.size (h : Root θ x) : 2^6288 ≤ x := by
  have he := handoff h.1.date h.2.2
  have hz : e (6288:ℕ) ≤ (x:ℝ) :=
    (e_mono (by simpa using he)).trans_eq (e_bits h.1.odd.pos)
  rw [e_nat] at hz
  exact_mod_cast hz

theorem Root.inactive (h : Root θ x) : ¬ Active θ x :=
  fun hx => (not_lt_of_ge h.2.2) hx.2.2.2

theorem Direct.terminal (h : Direct θ x) (ht : 1≤θ ∧ θ≤3) : Terminal x := by
  refine ⟨h.1.odd,h.1.unit,h.2,h.1.roof_lt,slot θ x+1,?_,h.1.desc ht⟩
  have hh := h.1.date
  unfold M at hh
  omega

def roots (θ : ℝ) := (range roof).filter (Root θ)
def direct (θ : ℝ) := (range roof).filter (Direct θ)

theorem root_iff : x∈roots θ ↔ Root θ x :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.1.roof_lt,h⟩⟩
theorem direct_iff : x∈direct θ ↔ Direct θ x :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.1.roof_lt,h⟩⟩

def dWide : ℝ := 12/127
def reward (y : ℕ) := e (dWide*bits y-D)/y
def ticket (y : ℕ) := e (753+c₀*(bits y-14233))/y

theorem reward_nn (y : ℕ) : 0≤reward y := div_nonneg (e_pos _).le (Nat.cast_nonneg _)
theorem ticket_nn (y : ℕ) : 0≤ticket y := div_nonneg (e_pos _).le (Nat.cast_nonneg _)

theorem ticket_eq (hy : 0<y) :
    ticket y=(2:ℝ)^753*((1:ℝ)/y*((y:ℝ)/(2:ℝ)^14233)^c₀) := by
  have he : (y:ℝ)/(2:ℝ)^14233=e (bits y-14233) := by
    rw [sub_eq_add_neg,e_add,e_neg,e_bits hy,div_eq_mul_inv]
    exact congrArg (fun z => (y:ℝ)*z⁻¹) (e_nat 14233).symm
  rw [ticket,he,e_add,mul_comm c₀]
  have hh : e ((bits y-14233)*c₀) = (e (bits y-14233))^c₀ :=
    Real.rpow_mul (by norm_num) _ _
  have h7 : e 753=(2:ℝ)^753 := e_nat 753
  rw [hh,h7]
  ring

theorem ticket_cap (h : Terminal y) :
    ticket y ≤ (2:ℝ)^755 * 1.04 * (1/(y:ℝ)) := by
  have hh : bits y < 14274 := by exact_mod_cast (bits_lt h.odd.pos h.roof_lt)
  have he : e (753+c₀*(bits y-14233)) ≤ e (755+c₀) :=
    e_mono (by unfold c₀;linarith only [hh])
  rw [e_add 755,show e 755=(2:ℝ)^755 from e_nat 755] at he
  rw [ticket,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_left (by linarith only [first_bounds.2.1]) (by positivity)))
    (Nat.cast_nonneg _)

theorem direct_paid (h : Direct θ y) (hn : (13130:ℝ) ≤ slot θ y) :
    e (c*bits y - β (slot θ y))/y ≤ ticket y := by
  have hh : bits y < 14274 := by exact_mod_cast (bits_lt h.1.odd.pos h.1.roof_lt)
  have hb := floor (slot θ y)
  unfold κ at hb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply e_mono
  unfold c c₀
  linarith only [hb,hn,hh]

theorem root_paid (h : Root θ y) :
    e (c*bits y - β (slot θ y))/y ≤ reward y := by
  have hh := h.2.2
  unfold g at hh
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply e_mono
  unfold c dWide
  linarith only [hh]

#print axioms Ready.unique
#print axioms Ready.history
#print axioms Root.size
#print axioms Direct.terminal
#print axioms direct_paid
#print axioms root_paid
#print axioms ticket_eq
#print axioms ticket_cap
end Frost

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open PhysicalProof
namespace Frost
variable {k : Kernel} (p : k.Rule) {x y m n : ℕ} {θ : ℝ}

structure Valid {k : Kernel} (p : k.Rule) : Prop where
  plain : k.credit=false
  rate : k.a=189/200
  discount : k.κ=κ
  level : p.α=α
  periods : p.fits

def Table : Prop :=
  ∃ (k : Kernel) (p : k.Rule), Valid p ∧ 0.000900 ≤ p.μ 0

def cash (k : Kernel) (m n x : ℕ) := (x:ℝ)^(c-1)*k.ice_fund20 m n x

include p in
theorem cash_nn (m n x : ℕ) : 0≤cash k m n x :=
  mul_nonneg (by positivity) (k.ice_fund20_cap p m n x).1

include p in
theorem cash_full (m n x : ℕ) :
    cash k m n x ≤ e (-β m)*k.value x 0*(x:ℝ)^(c-1) := by
  rw [cash,mul_comm]
  exact mul_le_mul_of_nonneg_right (k.ice_fund20_cap p m n x).2 (by positivity)

include p in
theorem cash_ceiling (m n x : ℕ) : cash k m n x ≤ (x:ℝ)^(c-1)*k.value x 0 := by
  have hb : e (-β m) ≤ 1 := by
    have h := nondecreasing (Nat.zero_le m)
    rw [zero] at h
    exact (e_mono (neg_nonpos.mpr h)).trans_eq (by simp [e])
  rw [mul_comm]
  exact (cash_full p m n x).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (k.value_nonneg _ (by decide)) hb) (by positivity))

include p in
theorem cash_offer (m n : ℕ) (hx : 0<x) :
    cash k m n x ≤ e (c*bits x-β m)/x := by
  refine (cash_full p m n x).trans ((mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (e_pos _).le (k.value_le x (by decide : 0≤11)))
      (by positivity)).trans_eq ?_)
  rw [show c-1= -(1-c) by ring,power_weight hx,← mul_div_assoc,
    mul_comm (e (-β m)),← e_add,sub_eq_add_neg]

theorem weighted_edge (h : Valid p) (hx : Odd x) (hy : Odd y) (he : collatzAccel y=x) :
    (x:ℝ)^(c-1)*k.w y ≤ (y:ℝ)^(c-1) := by
  have h₀ : 3*y+1 = 2^(Ray.valuation y)*x := by rw [← he];exact (two_pow_mul_collatzAccel y).symm
  rw [show c-1= -k.a by rw [h.rate];norm_num [c],Kernel.w]
  exact edge_scale (by exact_mod_cast hx.pos) (by exact_mod_cast hy.pos)
    (by positivity) k.ap (by exact_mod_cast h₀)

theorem move (h : Valid p) (hx : Odd x) (m n : ℕ) :
    cash k m (n+1) x ≤ ∑ y ∈ k.children 0 x, cash k (m+1) n y := by
  let z := k.carry x 0 * min (k.ice_limit20 m) (k.ice_limit20 m)
  let f := fun y l => k.flex k.ice_limit20 (n+1) (m+1) y l z
  have hf (y l : ℕ) (hy : y%3=0) : f y l=0 := by
    rw [show f y l=k.flex k.ice_limit20 (n+1) (m+1) y l z from rfl,
      Kernel.flex,k.no_move hy,zero_div]
  have hh := k.act_physical hx 0 f hf
  simp only [Kernel.tag,h.plain,Bool.false_eq_true,ite_false] at hh
  have he : e (-(k.κ*(↑(m+1:ℕ):ℝ))) = e (-(k.κ*m))/e k.κ := by
    rw [div_eq_mul_inv,← e_neg,← e_add]
    congr 1
    push_cast
    ring
  rw [cash,Kernel.ice_fund20,Kernel.flex]
  change (x:ℝ)^(c-1)*(e (-(k.κ*m))*(k.act x 0 f/e k.κ)) ≤ _
  rw [hh,sum_div,mul_sum,mul_sum]
  apply sum_le_sum
  intro y hy
  have hs := k.mem.mp hy
  have hw := weighted_edge p h hx hs.1.1 hs.2
  have hc : f y 0 ≤ k.flex k.ice_limit20 (n+1) (m+1) y 0 (k.ice_limit20 (m+1)) :=
    k.full_cap _ _ _ y (by decide) _
  have hp : 0 ≤ (x:ℝ)^(c-1)*k.w y :=
    mul_nonneg (by positivity) (k.w_pos y).le
  have hn := (p.flex_cap k.ice_limit20 k.ice_limit20_pos (n+1) (m+1) y
    (by decide : 0≤11) (k.ice_limit20_pos (m+1)).le).1
  have h₁ := (mul_le_mul_of_nonneg_left hc hp).trans (mul_le_mul_of_nonneg_right hw hn)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (div_nonneg (e_pos (-(k.κ*m))).le (e_pos k.κ).le)
  rw [cash,Kernel.ice_fund20,he]
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

def due (k : Kernel) (θ : ℝ) (x : ℕ) :=
  if Active θ x then cash k (slot θ x) (horizon θ x) x else 0

def inflow (k : Kernel) (θ : ℝ) (y : ℕ) :=
  if Active θ (collatzAccel y) ∧ Link y then
    cash k (slot θ (collatzAccel y)+1) (left θ (collatzAccel y)) y else 0

include p in
theorem due_nn (θ : ℝ) (x : ℕ) : 0 ≤ due k θ x := by
  rw [due]
  split
  · exact cash_nn p _ _ _
  · exact le_rfl

theorem horizon_active (ht : 1≤θ) (h : Active θ x) :
    left θ x+1=horizon θ x :=
  Nat.sub_add_cancel ((horizon_test ht h.2.1.2 (by decide : 0<1)).mpr
    ((coord_one θ).trans_le h.2.1.1))

theorem current (h : Valid p) (ht : 1≤θ) :
    (∑ x ∈ range roof, due k θ x) ≤ ∑ y ∈ range roof, inflow k θ y := by
  let A := (range roof).filter (fun y => Active θ (collatzAccel y) ∧ Link y)
  have hs (y : ℕ) (hy : y∈A) : collatzAccel y ∈ range roof :=
    mem_range.mpr ((mem_filter.mp hy).2.1.2.1.2.trans_le top_roof)
  unfold inflow
  rw [← sum_filter,← sum_fiberwise_of_maps_to (s:=A) (g:=collatzAccel) hs]
  apply sum_le_sum
  intro x _
  by_cases ha : Active θ x
  · have he : A.filter (fun y => collatzAccel y=x) = k.children 0 x := by
      ext y
      rw [mem_filter,mem_filter,k.mem]
      have hl : k.accepts 0 y ↔ Link y := by simp [Kernel.accepts,h.plain,Link]
      rw [hl]
      constructor
      · exact fun hy => ⟨hy.1.2.2,hy.2⟩
      · rintro ⟨hy,rfl⟩
        exact ⟨⟨mem_range.mpr (hy.small ha.2.1.2),ha,hy⟩,rfl⟩
    rw [due,ite_eq_left ha,← horizon_active ht ha,he]
    refine (move p h ha.1.odd _ _).trans_eq ?_
    apply sum_congr rfl
    intro y hy
    rw [(k.mem.mp hy).2]
  · rw [due,ite_eq_right ha]
    exact sum_nonneg fun _ _ => cash_nn p _ _ _

#print axioms move
#print axioms current
end Frost

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open PhysicalProof
namespace Frost
variable {k : Kernel} (p : k.Rule) {y m : ℕ} {θ : ℝ}

theorem lower_ratio {z : ℝ} (hz : 3^22 ≤ z) : 1.128*Ray.r z ≤ z^(c-1) := by
  have hp : 0<z := lt_of_lt_of_le (by norm_num) hz
  have h : 1.128 ≤ z^(c-c₀) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num : (0:ℝ)≤3^22) hz
      (by norm_num [c,c₀]))
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3)]
    apply power_bottom 11 100 <;> norm_num [c,c₀]
  rw [Ray.r,show c-1=(c-c₀)+(c₀-1) by ring,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem upper_ratio {z : ℝ} (hp : 0<z) (hz : z ≤ 3^23) : z^(c-1) ≤ 1.135*Ray.r z := by
  have h : z^(c-c₀) ≤ 1.135 := by
    refine le_trans (Real.rpow_le_rpow hp.le hz (by norm_num [c,c₀] : 0 ≤ c-c₀)) ?_
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3)]
    apply power_top 23 200 <;> norm_num [c,c₀]
  rw [Ray.r,show c-1=(c-c₀)+(c₀-1) by ring,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem entrance (h : Valid p) (ht : 1≤θ ∧ θ≤3) (hs : 0 < start (sites k) θ y) :
    (collatzAccel y:ℝ)<lowMark θ ∧ Ready θ 0 y ∧ inside θ y ∧
      start (sites k) θ y ≤ cash k 0 0 y := by
  have hn : y<2^144 := by
    by_contra hn
    rw [start,ite_eq_right hn] at hs
    exact (lt_irrefl _ hs).elim
  have hu := k.value_nonneg y (by decide : 0≤11)
  have hc := mul_nonneg hu (correction_nn ht.1 y)
  have hp : 0 ≤ k.value y 0*Ray.r y := mul_nonneg hu (by unfold Ray.r;positivity)
  rw [start,ite_eq_left hn,rawStart,site_mod p h.periods] at hs ⊢
  have hr : 0 < k.value y 0*Ray.signedAt 21 y θ := by linarith only [hc,hs]
  have hv : y%3≠0 := by
    intro he
    rw [Kernel.value,ite_eq_left he,zero_mul] at hr
    exact lt_irrefl _ hr
  have ho : Odd y := by
    by_contra hy
    rw [Ray.signedAt,ite_eq_right hy,mul_zero] at hr
    exact lt_irrefl _ hr
  rw [Ray.signedAt,ite_eq_left ho] at hr
  change 0 < k.value y 0*(Ray.r y*((if lowMark θ ≤ y then 1 else 0) -
    (if lowMark θ ≤ collatzAccel y then 1 else 0))) at hr
  have ha : lowMark θ ≤ y ∧ (collatzAccel y:ℝ)<lowMark θ := by
    split_ifs at hr with h₁ h₂
    · linarith only [hr]
    · exact ⟨h₁,not_le.mp h₂⟩
    · linarith only [hp,hr]
    · linarith only [hr]
  refine ⟨ha.2,.begin hn ha.2 ho hv,⟨ha.1,hn.trans_le tiny_top⟩,?_⟩
  have h₁ := lower_ratio ((lowMark_bounds ht).1.trans ha.1)
  unfold lowMark at ha
  rw [Ray.signedAt,ite_eq_left ho,ite_eq_left ha.1,ite_eq_right ha.2.not_ge,
    sub_zero,mul_one,cash,k.ice_fund20_zero p,zero,neg_zero,show e 0=1 by simp [e],one_mul]
  linarith only [hc,mul_le_mul_of_nonneg_left h₁ hu]

theorem low_back (h : Valid p) (ht : 1≤θ ∧ θ≤3)
    (ha : Active θ (collatzAccel y)) (hl : Link y) (hy : (y:ℝ)<lowMark θ)
    (m n : ℕ) : start (sites k) θ y + cash k m n y ≤ 0 := by
  have hu := k.value_nonneg y (by decide : 0≤11)
  have hp : 0 < (y:ℝ) := by exact_mod_cast hl.1.pos
  have hh : (y:ℝ)≤3^23 := hy.le.trans (lowMark_bounds ht).2
  have hyt : y<2^144 := by exact_mod_cast (hh.trans_lt (by norm_num : (3:ℝ)^23 < 2^144))
  have hx := ha.2.1.1
  have h₁ : (Ray.D 21 0:ℝ)*θ ≤ y := by
    have h₂ : (collatzAccel y:ℝ)+1 ≤ 2*((y:ℝ)+1) := by exact_mod_cast age_step y hl.1
    have h₃ : (1:ℝ)≤y := by exact_mod_cast (show 1≤y from hl.1.pos)
    unfold lowMark at hx
    linarith only [hx,h₂,h₃]
  unfold lowMark at hy hx
  rw [start,ite_eq_left hyt,rawStart,site_mod p h.periods,Ray.signedAt,ite_eq_left hl.1,
    ite_eq_right hy.not_ge,ite_eq_left hx,correction,ite_eq_left hl.1,Ray.block,
    Nat.cast_ofNat,ite_eq_left h₁,ite_eq_right hy.not_ge]
  have hm := upper_ratio hp hh
  unfold Ray.r at hm ⊢
  linarith only [cash_ceiling p m n y,mul_le_mul_of_nonneg_left hm hu]

def charge (θ : ℝ) (y : ℕ) :=
  (if Root θ y then reward y else 0) + (if Direct θ y then ticket y else 0)

theorem charge_nn (θ : ℝ) (y : ℕ) : 0 ≤ charge θ y := by
  rw [charge]
  exact add_nonneg (by split;exact reward_nn y;exact le_rfl)
    (by split;exact ticket_nn y;exact le_rfl)

theorem high_charge (h : Direct θ y) : ticket y ≤ charge θ y := by
  rw [charge,ite_eq_left h]
  exact le_add_of_nonneg_left (by split;exact reward_nn _;exact le_rfl)

theorem root_charge (h : Root θ y) : reward y ≤ charge θ y := by
  rw [charge,ite_eq_left h]
  exact le_add_of_nonneg_right (by split;exact ticket_nn _;exact le_rfl)

def cost (p : k.Rule) (θ : ℝ) (y : ℕ) :=
  due k θ y+invoice p θ y+charge θ y

theorem cost_parts (ht : 1≤θ) (y : ℕ) :
    0 ≤ cost p θ y ∧ invoice p θ y ≤ cost p θ y ∧ charge θ y ≤ cost p θ y := by
  have a := invoice_nn p ht y
  have b := due_nn p θ y
  have d := charge_nn θ y
  unfold cost
  exact ⟨add_nonneg (add_nonneg b a) d,(le_add_of_nonneg_left b).trans
    (le_add_of_nonneg_right d),le_add_of_nonneg_left (add_nonneg b a)⟩

theorem high (ht : 1≤θ ∧ θ≤3)
    (r : Ready θ m y) (hy : top≤y) (n : ℕ) : cash k m n y ≤ cost p θ y := by
  by_cases hu : (↑(m+1:ℕ):ℝ) ≤ 13130
  · have hp : lowMark θ≤y := (lowMark_bounds ht).2.trans
      (by exact_mod_cast low_top.le.trans hy : (3:ℝ)^23 ≤ y)
    have hh := r.date
    unfold M at hh
    have hb := fast_ge (r.history hp) (by omega) hu (real_high hy)
    refine le_trans ?_ (cost_parts p ht.1 y).2.1
    refine le_trans ?_ (le_add_of_nonneg_right
      (drop_nn (V:=sites k) (fun x => k.value_nonneg x (by decide)) y))
    refine le_trans ?_ (le_add_of_nonneg_right (p.ice_bill20_nn ht.1 y))
    have h₀ : 0 ≤ k.ice_lines20 θ y := sum_nonneg fun _ _ =>
      mul_nonneg (e_pos _).le (k.layer_nn _ ht.1 (by decide) _ _)
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg h₀ (short_nn _ _)))
    exact (cash_ceiling p m n y).trans ((mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) y) (c-1))
      (k.value_le y (by decide : 0≤11))).trans hb)
  · have h₁ : Direct θ y := ⟨by rw [r.slot_eq];exact r,hy⟩
    have h₂ : (13130:ℝ) ≤ slot θ y := by
      rw [r.slot_eq]
      have hv : ¬m+1≤13130 := by exact_mod_cast hu
      exact_mod_cast (show 13130≤m by omega)
    have he := direct_paid h₁ h₂
    rw [r.slot_eq] at he
    exact (cash_offer p m n r.odd.pos).trans (he.trans ((high_charge h₁).trans
      (cost_parts p ht.1 y).2.2))

theorem assign (h : Valid p) (ht : 1≤θ ∧ θ≤3)
    (r : Ready θ m y) (hl : lowMark θ≤y) :
    cash k m (left θ (collatzAccel y)) y ≤ cost p θ y := by
  by_cases hh : top≤y
  · exact high p ht r hh _
  by_cases hr : D ≤ β m + g*bits y
  · have ht' : Root θ y := by rw [Root,r.slot_eq];exact ⟨r,⟨hl,not_le.mp hh⟩,hr⟩
    have he := root_paid ht'
    rw [r.slot_eq] at he
    exact (cash_offer p _ _ r.odd.pos).trans (he.trans
      ((root_charge ht').trans (cost_parts p ht.1 y).2.2))
  rcases eq_or_lt_of_le r.date with he|he
  · subst m
    refine (cash_full p _ _ _).trans ?_
    refine le_trans ?_ (cost_parts p ht.1 y).2.1
    refine le_trans ?_ (le_add_of_nonneg_left
      (add_nonneg (k.ice_baseline_nn ht.1 y) (p.ice_bill20_nn ht.1 y)))
    have hq : 3^21 ≤ y := by
      exact_mod_cast (show (3:ℝ)^21 ≤ y from (by norm_num : (3:ℝ)^21≤3^22).trans
        ((lowMark_bounds ht).1.trans hl))
    rw [dropped,ite_eq_left ⟨hq,(not_le.mp hr).le⟩,site_mod p h.periods]
  · have ha : Active θ y := by
      rw [Active,r.slot_eq]
      exact ⟨r,⟨hl,not_le.mp hh⟩,he,not_le.mp hr⟩
    rw [cost,due,ite_eq_left ha,r.slot_eq,invoice]
    refine le_trans ?_ (le_add_of_nonneg_right (charge_nn _ _))
    refine le_trans ?_ (add_le_add le_rfl (le_add_of_nonneg_right
      (drop_nn (V:=sites k) (fun x => k.value_nonneg x (by decide)) y)))
    exact p.ice_tick20 h.periods h.level h.discount ht.1 (r.history hl)
      (not_le.mp hh) (r.parent ht) he (not_le.mp hr).le

theorem budget (h : Valid p) (ht : 1≤θ ∧ θ≤3) (y : ℕ) :
    start (sites k) θ y + inflow k θ y ≤ cost p θ y := by
  by_cases hs : 0 < start (sites k) θ y
  · obtain ⟨hx,hr,hi,he⟩ := entrance p h ht hs
    have hn : ¬(Active θ (collatzAccel y) ∧ Link y) :=
      fun ha => (not_lt_of_ge ha.1.2.1.1) hx
    have hl : left θ (collatzAccel y)=0 := by
      have hu := (horizon_test ht.1 (hr.parent ht) (j:=1) (by decide)).not.mpr
        (not_le.mpr (show (collatzAccel y:ℝ)<coord θ 1 by rw [coord_one];exact hx))
      unfold left
      omega
    rw [inflow,ite_eq_right hn,add_zero]
    refine he.trans ?_
    have hh := assign p h ht hr hi.1
    rwa [hl] at hh
  · rw [inflow]
    split
    · rename_i hy
      by_cases hl : lowMark θ≤y
      · have hr := Ready.edge hy.1.1 hy.1.2 hy.2
        exact (add_le_of_nonpos_left (not_lt.mp hs)).trans (assign p h ht hr hl)
      · exact (low_back p h ht hy.1 hy.2 (not_le.mp hl) _ _).trans (cost_parts p ht.1 y).1
    · rw [add_zero]
      exact (not_lt.mp hs).trans (cost_parts p ht.1 y).1

theorem balance (h : Valid p) (ht : 1≤θ ∧ θ≤3) :
    ∑ y ∈ range roof, start (sites k) θ y ≤
      (∑ y ∈ range roof, invoice p θ y) +
      ((∑ x ∈ roots θ, reward x) + ∑ y ∈ direct θ, ticket y) := by
  have hb := sum_le_sum (s:=range roof) fun y _ => budget p h ht y
  simp only [cost,charge,sum_add_distrib] at hb
  rw [roots,direct,sum_filter,sum_filter]
  linarith only [hb,current p h ht.1]

def Routed : Prop := ∀ θ : ℝ, 1≤θ ∧ θ≤3 →
      (∑ x ∈ roots θ, reward x) + (∑ y ∈ direct θ, ticket y) ≤ ∑ y ∈ sources, ticket y

theorem production (t : Table) (v : Duration.Profile) (f : Routed) :
    0.000150 ≤ ∑ y ∈ sources, ticket y := by
  obtain ⟨g⟩ := Ray.catalog_exists 9002 14234
  obtain ⟨k,p,h,hμ⟩ := t
  have hp := positive p g v h.periods h.level h.discount hμ
  have hb := hp.trans (g.law.mono (g:=fun i =>
      (∑ y ∈ range roof, invoice p (g.cut i) y) + (∑ y ∈ sources, ticket y))
    (fun i hi => (balance p h (g.support i hi)).trans
      (add_le_add le_rfl (f _ (g.support i hi)))))
  rw [g.law.add,g.law.const] at hb
  linarith only [hb]

#print axioms entrance
#print axioms low_back
#print axioms budget
#print axioms production
end Frost

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Frost.Growth

def first (x : ℕ) := if x%3=1 then (4*x-1)/3 else (2*x-1)/3
def gap (x : ℕ) := if x%3=1 then 2 else 1
def side (l x : ℕ) := if x%3=1 then l else l-1
def next (l : ℕ) := min 13 (l+2)
def up (x : ℕ) := 4*x+1

variable {i j x y z l m n : ℕ} {θ : ℝ}

theorem first_identity (hx : x%3≠0) : 3*first x+1=2^(gap x)*x := by
  unfold first gap
  split <;> norm_num <;> omega

theorem first_props (ho : Odd x) (hu : x%3≠0) :
    Odd (first x) ∧ collatzAccel (first x)=x ∧ Ray.valuation (first x)≤2 := by
  obtain ⟨hg,he⟩ := Kernel.realize ho (first_identity hu)
  rw [hg]
  exact ⟨(Ray.isOdd _).mp (by rw [hg];unfold gap;split <;> decide),
    he,by unfold gap;split <;> decide⟩

theorem first_small (hx : x<top) : first x < 4*top := by
  have hp : 0<top := Nat.two_pow_pos _
  unfold first
  split <;> omega

theorem up_props (ho : Odd x) :
    Odd (up x) ∧ collatzAccel (up x)=collatzAccel x ∧ 2 < Ray.valuation (up x) := by
  have hg := (Ray.isOdd _).mpr ho
  have hpow : 2^(Ray.valuation x)*collatzAccel x=3*x+1 := two_pow_mul_collatzAccel x
  have hh : 3*up x+1=2^(Ray.valuation x+2)*collatzAccel x := by
    rw [pow_add,mul_right_comm,hpow]
    unfold up
    ring
  obtain ⟨h₁,h₂⟩ := Kernel.realize (odd_collatzAccel x) hh
  exact ⟨(Ray.isOdd _).mp (by omega),h₂,by omega⟩

theorem disjoint (hx : Odd x) (hu : x%3≠0) (hy : Odd y) : first x ≠ up y := by
  intro he
  have h := (first_props hx hu).2.2
  rw [he] at h
  exact (not_lt_of_ge h) (up_props hy).2.2

theorem up_inj : Function.Injective up := by
  intro x y h
  unfold up at h
  omega

theorem first_inj (hx : Odd x) (hu : x%3≠0) (hy : Odd y) (hv : y%3≠0)
    (h : first x=first y) : x=y :=
  (first_props hx hu).2.1.symm.trans ((congrArg collatzAccel h).trans (first_props hy hv).2.1)

/-- The offset two pays for the affine term even when a credit is spent
on a side step of gap one. The index i counts side departures only. -/
def baseSize : ℕ := 2^6286
def Rank (i l y : ℕ) := (4^i*baseSize+2*3^i)*2^l ≤ 3^i*y

theorem Rank.seed (hx : 2^6288 ≤ x) : Rank 0 0 (first x) := by
  have hp : baseSize ≥ 2 := by unfold baseSize;decide +kernel
  have hv : 4*baseSize ≤ x := (by unfold baseSize;decide +kernel : 4*baseSize=2^6288).trans_le hx
  simp only [Rank,pow_zero,one_mul,mul_one]
  unfold first
  split <;> omega

theorem Rank.floor (h : Rank i l y) : baseSize ≤ y := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(3:ℕ)^i)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) i)).trans
    ((Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)).trans h))

theorem Rank.rise (h : Rank i l y) : Rank i (next l) (up y) := by
  have hh : 2^(next l) ≤ 2^l*4 := by
    rw [show 4=(2:ℕ)^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right 4 h).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by unfold up;omega)

theorem Rank.take (h : Rank i l y) (hl : 0<l) (hu : y%3≠0) :
    Rank (i+1) (side l y) (first y) := by
  have hp : 2^l*2^gap y=2^side l y*4 := by
    unfold gap side
    split
    · rfl
    · rw [← pow_add,show 4=(2:ℕ)^2 from rfl,← pow_add]
      congr 1
      omega
  have hb := Nat.mul_le_mul_right (2^gap y) h
  rw [Nat.mul_assoc,Nat.mul_assoc,hp,Nat.mul_comm y,← first_identity hu] at hb
  have he : 3^i ≤ 3^i*2^(side l y) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [Rank,pow_succ,pow_succ]
  have hn : 3^i ≤ 2*(3^i * 2^(side l y)) := he.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))
  linarith only [hb,hn]

theorem Rank.limit (h : Rank i l y) (hy : y < 16*top) : i < 19158 := by
  by_contra! hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  have he : (3:ℕ)^19158*(16*top) ≤ 4^19158*baseSize := by
    unfold top baseSize
    decide +kernel
  have hh : (3:ℕ)^(19158+k)*(16*top) ≤ 4^(19158+k)*baseSize := by
    rw [pow_add,pow_add,Nat.mul_right_comm _ _ (16*top),Nat.mul_right_comm _ _ baseSize]
    exact Nat.mul_le_mul he (Nat.pow_le_pow_left (by decide) k)
  have hb := hh.trans ((Nat.le_add_right _ (2*3^(19158+k))).trans
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)).trans h))
  exact (not_lt_of_ge hb) (Nat.mul_lt_mul_of_pos_left hy (by positivity))

def Stop (y : ℕ) : Prop := top≤y ∧ y%3≠0
def Take (l y : ℕ) : Prop := y<top ∧ y%3≠0 ∧ 0<l

/-- Siblings replace the current gap. They leave the accelerated
parent unchanged, so the stopping age only increases at a side edge. -/
inductive Walk (θ : ℝ) : ℕ → ℕ → Prop where
  | start {x : ℕ} (h : Root θ x) : Walk θ 0 (first x)
  | rise {l y : ℕ} (w : Walk θ l y) (hn : ¬ Stop y) : Walk θ (next l) (up y)
  | branch {l y : ℕ} (w : Walk θ l y) (h : Take l y) : Walk θ (side l y) (first y)

theorem Walk.odd (w : Walk θ l y) : Odd y := by
  induction w with
  | start h => exact (first_props h.1.odd h.1.unit).1
  | rise _ _ ih => exact (up_props ih).1
  | branch _ h ih => exact (first_props ih h.2.1).1

theorem Walk.cap (w : Walk θ l y) : l ≤ 13 := by
  induction w with
  | start => decide
  | rise => exact min_le_left _ _
  | branch _ _ ih => unfold side;split <;> omega

theorem Walk.size (w : Walk θ l y) : y<16*top ∧ (y%3=0 → y<4*top) := by
  induction w with
  | start h =>
    have hv := first_small h.2.1.2
    exact ⟨by omega,fun _ => hv⟩
  | @rise l y _ hn ih =>
    have hu : y<4*top := by
      by_cases h : y%3=0
      · exact ih.2 h
      have hh : y<top := lt_of_not_ge fun he => hn ⟨he,h⟩
      omega
    unfold up
    refine ⟨by omega,?_⟩
    intro hh
    have hy : y<top := lt_of_not_ge fun he => hn ⟨he,by omega⟩
    omega
  | branch _ h _ =>
    have hv := first_small h.1
    exact ⟨by omega,fun _ => hv⟩

theorem Walk.rank (w : Walk θ l y) : ∃ i, Rank i l y := by
  induction w with
  | start h => exact ⟨0,Rank.seed h.size⟩
  | rise _ _ ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,hi.rise⟩
  | branch _ h ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i+1,hi.take h.2.2 h.2.1⟩

theorem Walk.high (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) : lowMark θ≤y := by
  obtain ⟨_,h⟩ := w.rank
  exact (lowMark_bounds ht).2.trans
    (by exact_mod_cast ((by unfold baseSize;decide +kernel : 3^23≤baseSize).trans h.floor))

theorem Walk.desc (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) :
    ∃ i n, Rank i l y ∧ 0<n ∧ n≤M+2+i ∧ Desc y n := by
  induction w with
  | @start x h =>
    refine ⟨0,slot θ x+1+1,Rank.seed h.size,by omega,?_,?_⟩
    · have hn := h.1.date
      omega
    · exact (h.1.desc ht).next h.2.1.2 (first_props h.1.odd h.1.unit).2.1
  | rise h _ ih =>
    obtain ⟨i,n,h₁,h₂,h₃,h₄⟩ := ih
    exact ⟨i,n,h₁.rise,h₂,h₃,h₄.sibling h₂ (up_props h.odd).2.1⟩
  | branch h hh ih =>
    obtain ⟨i,n,h₁,h₂,h₃,h₄⟩ := ih
    exact ⟨i+1,n+1,h₁.take hh.2.2 hh.2.1,by omega,by omega,
      h₄.next hh.1 (first_props h.odd hh.2.1).2.1⟩

theorem Walk.terminal (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) (hs : Stop y) : Terminal y := by
  have hr : 16*top ≤ roof := by unfold top roof;decide +kernel
  have hy := w.size.1
  obtain ⟨i,n,hrk,_,hd,he⟩ := w.desc ht
  refine ⟨w.odd,hs.2,hs.1,hy.trans_le hr,n,?_,he⟩
  have hh := hrk.limit hy
  unfold M at hd
  omega

private theorem barred (ht : lowMark θ≤collatzAccel y) (ha : ¬Active θ (collatzAccel y))
    (r : Ready θ n y) : False := by
  cases r with
  | begin _ h _ _ => exact (not_lt_of_ge ht) h
  | edge p hg _ => exact ha (by rw [Active,p.slot_eq];exact ⟨p,hg⟩)

theorem Walk.parent (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) :
    lowMark θ≤collatzAccel y ∧ ¬ Active θ (collatzAccel y) := by
  induction w with
  | start h =>
    rw [(first_props h.1.odd h.1.unit).2.1]
    exact ⟨h.2.1.1,h.inactive⟩
  | rise p _ ih => rw [(up_props p.odd).2.1];exact ih
  | branch p h ih =>
    rw [(first_props p.odd h.2.1).2.1]
    exact ⟨p.high ht,fun ha => barred ih.1 ih.2 ha.1⟩

theorem Walk.blocked (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) (n : ℕ) : ¬ Ready θ n y :=
  barred (w.parent ht).1 (w.parent ht).2

theorem Walk.unique_of_eq (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3)
    (p : Walk θ i z) (he : y=z) : l=i := by
  induction w generalizing i z with
  | start h =>
    cases p with
    | start => rfl
    | rise p _ => exact (disjoint h.1.odd h.1.unit p.odd he).elim
    | branch p h' =>
      have hu := first_inj h.1.odd h.1.unit p.odd h'.2.1 he
      exact (p.blocked ht _ (hu ▸ h.1)).elim
  | rise r _ ih =>
    cases p with
    | start h => exact (disjoint h.1.odd h.1.unit r.odd he.symm).elim
    | rise p _ => exact congrArg next (ih p (up_inj he))
    | branch p h => exact (disjoint p.odd h.2.1 r.odd he.symm).elim
  | branch r h ih =>
    cases p with
    | start h' =>
      have hu := first_inj r.odd h.2.1 h'.1.odd h'.1.unit he
      exact (r.blocked ht _ (hu.symm ▸ h'.1)).elim
    | rise p _ => exact (disjoint r.odd h.2.1 p.odd he).elim
    | branch p h' =>
      have hu := first_inj r.odd h.2.1 p.odd h'.2.1 he
      exact congrArg₂ side (ih p hu) hu

def label (θ : ℝ) (y : ℕ) :=
  if h : ∃ i, Walk θ i y then Classical.choose h else 0

theorem Walk.label_eq (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) : label θ y=l := by
  rw [label,dite_eq_left (show ∃ i, Walk θ i y from ⟨l,w⟩)]
  exact w.unique_of_eq ht (Classical.choose_spec (show ∃ i, Walk θ i y from ⟨l,w⟩)) rfl
    |>.symm

def tree (θ : ℝ) := (range (16*top)).filter fun y => Walk θ (label θ y) y
def leaves (θ : ℝ) := (tree θ).filter Stop
def live (θ : ℝ) := (tree θ).filter fun y => ¬Stop y
def branch (θ : ℝ) := (live θ).filter fun y => Take (label θ y) y

theorem mem_tree (hy : y∈tree θ) : Walk θ (label θ y) y := (mem_filter.mp hy).2

theorem Walk.mem (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) : y∈tree θ :=
  mem_filter.mpr ⟨mem_range.mpr w.size.1,by rw [w.label_eq ht];exact w⟩

theorem live_walk (hy : y∈live θ) : Walk θ (label θ y) y := mem_tree (mem_filter.mp hy).1

theorem branch_walk (hy : y∈branch θ) : Walk θ (label θ y) y :=
  live_walk (mem_filter.mp hy).1

theorem leaf_separation (ht : 1≤θ ∧ θ≤3) : Disjoint (leaves θ) (direct θ) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  exact (mem_tree (mem_filter.mp hx).1).blocked ht _ (direct_iff.mp hy).1

theorem terminal_set (ht : 1≤θ ∧ θ≤3) : leaves θ ∪ direct θ ⊆ sources := by
  intro x hx
  apply source_iff.mpr
  rcases mem_union.mp hx with h|h
  · exact (mem_tree (mem_filter.mp h).1).terminal ht (mem_filter.mp h).2
  · exact (direct_iff.mp h).terminal ht

#print axioms Walk.unique_of_eq
#print axioms Walk.terminal
#print axioms terminal_set
end Frost.Growth

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Frost.Growth

/-- A local presentation of the existing Wide depth-independent support.
A side term is zero at zero credit or at an ordinary multiple of three. -/
def rSide (x : ℕ) := if x%3=1 then 206874221 else 387518636

structure Support (w : ℕ → ℕ → ℕ) : Prop where
  low : ∀ y, 156604 ≤ w 0 y
  high : ∀ i y, i≤13 → w i y ≤ 134217727
  row : ∀ i y, i≤13 →
    268435456*w i y ≤ 76501058*w (next i) (up y) +
      if y%3≠0 ∧ 0 < i then rSide y*w (side i y) (first y) else 0

def σ : ℝ := 115/127
def H (x : ℕ) := (3*(x:ℝ)+1)/4
def coeff := e (-D)/156604
def power (y : ℕ) := (H y)^(-σ)
def capital (w : ℕ → ℕ → ℕ) (i y : ℕ) := coeff*w i y*power y
def wage (w : ℕ → ℕ → ℕ) (θ : ℝ) (y : ℕ) := capital w (label θ y) y

variable {x y i : ℕ} {θ : ℝ} {w : ℕ → ℕ → ℕ}

theorem H_pos (x : ℕ) : 0 < H x := by unfold H;positivity
theorem coeff_pos : 0 < coeff := div_pos (e_pos _) (by norm_num)
theorem power_pos (y : ℕ) : 0 < power y := Real.rpow_pos_of_pos (H_pos y) _
theorem wage_nn (w : ℕ → ℕ → ℕ) (θ : ℝ) (y : ℕ) : 0 ≤ wage w θ y :=
  mul_nonneg (mul_nonneg coeff_pos.le (Nat.cast_nonneg _)) (power_pos _).le

private theorem compare {s v : ℝ} (hs : 0<s) (hv : 0≤v)
    (h : v^127 ≤ (s^115)⁻¹) : v ≤ s^(-σ) := by
  apply (pow_le_pow_iff_left₀ hv (by positivity) (by decide : (127:ℕ) ≠ 0)).mp
  rw [Real.rpow_neg hs.le,inv_pow,← Real.rpow_mul_natCast hs.le,
    show σ*(↑(127:ℕ):ℝ) = ↑(115:ℕ) by norm_num [σ],Real.rpow_natCast]
  exact h

theorem r_up : (76501058:ℝ)/268435456 ≤ (4:ℝ)^(-σ) :=
  compare (by norm_num) (by norm_num) (by norm_num)

theorem r_one : (206874221:ℝ)/268435456 ≤ (4/3:ℝ)^(-σ) :=
  compare (by norm_num) (by norm_num) (by norm_num)

theorem r_two : (387518636:ℝ)/268435456 ≤ (2/3:ℝ)^(-σ) :=
  compare (by norm_num) (by norm_num) (by norm_num)

theorem rises (y : ℕ) :
    (76501058:ℝ)/268435456*power y ≤ power (up y) := by
  have h : H (up y)=4*H y := by unfold H up;push_cast;ring
  rw [power,power,h,Real.mul_rpow (by norm_num) (H_pos y).le]
  exact mul_le_mul_of_nonneg_right r_up (power_pos y).le

theorem branches (hy : y%3≠0) :
    (rSide y:ℝ)/268435456*power y ≤ power (first y) := by
  have hh : 3*(first y:ℝ)+1=2^gap y*y := by exact_mod_cast first_identity hy
  have hr : H (first y) ≤ (2^gap y/3:ℝ)*H y := by
    unfold H
    rw [hh]
    linarith only [show (0:ℝ) ≤ 2^gap y by positivity]
  have hv : (rSide y:ℝ)/268435456 ≤ (2^gap y/3:ℝ)^(-σ) := by
    unfold rSide gap
    split
    · norm_num
      exact r_one
    · norm_num
      have h₂ := r_two
      norm_num at h₂
      exact h₂
  unfold power
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (H_pos _) hr
    (by norm_num [σ] : -σ≤0))
  rw [Real.mul_rpow (by positivity) (H_pos _).le]
  exact mul_le_mul_of_nonneg_right hv (power_pos _).le

theorem balance_at (hs : Support w) (hi : i ≤ 13) (hn : ¬ Stop y) :
    capital w i y ≤ capital w (next i) (up y) +
      (if Take i y then capital w (side i y) (first y) else 0) := by
  have hu := mul_le_mul_of_nonneg_left (rises y)
    (mul_nonneg coeff_pos.le (Nat.cast_nonneg (α:=ℝ) (w (next i) (up y))))
  have h := hs.row i y hi
  have hc : 0 ≤ coeff*power y := mul_nonneg coeff_pos.le (power_pos _).le
  unfold capital
  by_cases ht : y%3≠0 ∧ 0 < i
  · have ha : Take i y := ⟨lt_of_not_ge (fun hh => hn ⟨hh,ht.1⟩),ht⟩
    rw [ite_eq_left ht] at h
    rw [ite_eq_left ha]
    have h₁ : (268435456:ℝ)*w i y ≤
        76501058*w (next i) (up y) + (rSide y:ℝ)*w (side i y) (first y) := by
      exact_mod_cast h
    have hv := mul_le_mul_of_nonneg_left (branches ht.1)
      (mul_nonneg coeff_pos.le (Nat.cast_nonneg (α:=ℝ) (w (side i y) (first y))))
    linarith only [hu,hv,mul_le_mul_of_nonneg_left h₁ hc]
  · have ha : ¬ Take i y := fun he => ht he.2
    rw [ite_eq_right ht,add_zero] at h
    rw [ite_eq_right ha,add_zero]
    have h₁ : (268435456:ℝ)*w i y ≤ 76501058*w (next i) (up y) := by exact_mod_cast h
    linarith only [hu,mul_le_mul_of_nonneg_left h₁ hc]

theorem weight_eq (hy : 0 < y) : (y:ℝ)^(-σ) = e (dWide*bits y)/y := by
  rw [show -σ= -(1-dWide) by norm_num [σ,dWide]]
  exact power_weight hy dWide

theorem entrance (s : Support w) (h : Root θ x) : reward x ≤ capital w 0 (first x) := by
  have hx : 0<(x:ℝ) := by exact_mod_cast h.1.odd.pos
  have hh : H (first x) ≤ x := by
    have he : 3*(first x:ℝ)+1=2^gap x*x := by exact_mod_cast first_identity h.1.unit
    unfold H
    rw [he,div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm (x:ℝ)]
    exact mul_le_mul_of_nonneg_right (by unfold gap;split <;> norm_num) hx.le
  have hp : (x:ℝ)^(-σ) ≤ power (first x) :=
    Real.rpow_le_rpow_of_nonpos (H_pos _) hh (by norm_num [σ])
  have hw : e (-D) ≤ coeff*w 0 (first x) := by
    rw [coeff,div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.low (first x)) (e_pos _).le
  refine le_trans (le_of_eq ?_) (mul_le_mul hw hp (by positivity)
    (mul_nonneg coeff_pos.le (Nat.cast_nonneg _)))
  rw [weight_eq h.1.odd.pos,reward,sub_eq_add_neg,e_add]
  ring

theorem terminal (s : Support w) (h : Walk θ i y) :
    capital w i y ≤ ticket y := by
  have hy : 0 < (y:ℝ) := by exact_mod_cast h.odd.pos
  have ht : y<2^14237 := h.size.1.trans_le (by unfold top;decide +kernel)
  have hu : bits y<14237 := by exact_mod_cast bits_lt h.odd.pos ht
  have he : coeff*w i y ≤ e (-D)*e 9.75 := by
    have hf : (w i y:ℝ) ≤ 134217727 := by exact_mod_cast s.high i y h.cap
    have hd : (134217727:ℝ)/156604 ≤ e 9.75 := by
      unfold e
      apply power_bottom 39 4 <;> norm_num
    rw [coeff,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hf (by norm_num)).trans hd) (e_pos _).le
  have hv : power y ≤ e 0.416*(y:ℝ)^(-σ) := by
    have hh : (y:ℝ)/(4/3) ≤ H y := by unfold H;linarith only [hy]
    refine le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hh
      (by norm_num [σ] : -σ≤0)) ?_
    rw [Real.div_rpow hy.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤4/3),
      div_inv_eq_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤4/3) (by norm_num [σ] : σ≤1)).trans ?_
    rw [Real.rpow_one]
    unfold e
    apply power_bottom 52 125 <;> norm_num
  refine (mul_le_mul he hv (power_pos _).le
    (mul_nonneg (e_pos _).le (e_pos _).le)).trans ?_
  rw [weight_eq h.odd.pos,ticket]
  have hh : e (-D+9.75+0.416+dWide*bits y) ≤ e (753+c₀*(bits y-14233)) :=
    e_mono (by unfold dWide D c₀;linarith only [hu])
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hh hy.le)
  rw [e_add,e_add,e_add]
  ring

#print axioms balance_at
#print axioms entrance
#print axioms terminal
end Frost.Growth

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Frost.Growth
variable {w : ℕ → ℕ → ℕ} {θ : ℝ} {x y : ℕ}

theorem initial_value (s : Support w) (ht : 1≤θ ∧ θ≤3) (hx : x∈roots θ) :
    reward x ≤ wage w θ (first x) := by
  have h := root_iff.mp hx
  rw [wage,(Walk.start h).label_eq ht]
  exact entrance s h

theorem live_value (s : Support w) (ht : 1≤θ ∧ θ≤3) (hy : y ∈ live θ) :
    wage w θ y ≤ wage w θ (up y) +
      (if Take (label θ y) y then wage w θ (first y) else 0) := by
  have h := live_walk hy
  have hn := (mem_filter.mp hy).2
  have hu := balance_at s h.cap hn
  unfold wage
  rw [(Walk.rise h hn).label_eq ht]
  by_cases ha : Take (label θ y) y
  · rw [ite_eq_left ha,(Walk.branch h ha).label_eq ht]
    rwa [ite_eq_left ha] at hu
  · rw [ite_eq_right ha]
    rwa [ite_eq_right ha] at hu

theorem direct_image (θ : ℝ) : Set.InjOn first (roots θ) := by
  intro x hx y hy
  have a := (root_iff.mp hx).1
  have b := (root_iff.mp hy).1
  exact first_inj a.odd a.unit b.odd b.unit

theorem side_image (θ : ℝ) : Set.InjOn first (branch θ) := by
  intro x hx y hy
  exact first_inj (branch_walk hx).odd (mem_filter.mp hx).2.2.1
    (branch_walk hy).odd (mem_filter.mp hy).2.2.1

theorem separated (ht : 1≤θ ∧ θ≤3) :
    Disjoint ((roots θ).image first) ((live θ).image up ∪ (branch θ).image first) ∧
    Disjoint ((live θ).image up) ((branch θ).image first) := by
  constructor
  · refine disjoint_left.mpr ?_
    intro z hz hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hr := (root_iff.mp hx).1
    rcases mem_union.mp hu with h|h
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact disjoint hr.odd hr.unit (live_walk hy).odd he.symm
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      have ha := first_inj (branch_walk hy).odd (mem_filter.mp hy).2.2.1 hr.odd hr.unit he
      subst y
      exact (branch_walk hy).blocked ht _ hr
  · refine disjoint_left.mpr ?_
    intro z hu hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,he⟩ := mem_image.mp hv
    exact disjoint (branch_walk hy).odd (mem_filter.mp hy).2.2.1 (live_walk hx).odd he

theorem included (ht : 1≤θ ∧ θ≤3) :
    (roots θ).image first ∪ ((live θ).image up ∪ (branch θ).image first) ⊆ tree θ := by
  intro z hz
  rcases mem_union.mp hz with hr|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (Walk.start (root_iff.mp hx)).mem ht
  rcases mem_union.mp h with hu|hv
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact (Walk.rise (live_walk hy) (mem_filter.mp hy).2).mem ht
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact (Walk.branch (branch_walk hy) (mem_filter.mp hy).2).mem ht

theorem support_mass (s : Support w) (ht : 1≤θ ∧ θ≤3) :
    ∑ x ∈ roots θ, reward x ≤ ∑ y ∈ leaves θ, ticket y := by
  have h := sum_le_sum_of_subset_of_nonneg (included ht) (f:=wage w θ)
    (fun y _ _ => wage_nn _ _ _)
  rw [sum_union (separated ht).1,sum_union (separated ht).2,
    sum_image (direct_image θ),sum_image up_inj.injOn,sum_image (side_image θ)] at h
  have h₁ := sum_le_sum (s:=roots θ) fun _ hx => initial_value s ht hx
  have h₂ := sum_le_sum (s:=live θ) fun _ hy => live_value s ht hy
  rw [sum_add_distrib,← sum_filter] at h₂
  have ht' : (∑ y ∈ leaves θ, wage w θ y)+(∑ y ∈ live θ, wage w θ y) =
      ∑ y ∈ tree θ, wage w θ y := sum_filter_add_sum_filter_not _ _ _
  have hh : ∑ y ∈ leaves θ, wage w θ y ≤ ∑ y ∈ leaves θ, ticket y :=
    sum_le_sum fun y hy => terminal s (mem_tree (mem_filter.mp hy).1)
  unfold branch at h
  linarith only [h,h₁,h₂,ht',hh]

theorem routes (s : Support w) : Routed := by
  intro θ ht
  refine (add_le_add (support_mass s ht) le_rfl).trans ?_
  rw [← sum_union (leaf_separation ht)]
  exact sum_le_sum_of_subset_of_nonneg (terminal_set ht) fun y _ _ => ticket_nn y

#print axioms separated
#print axioms included
#print axioms support_mass
#print axioms routes
end Frost.Growth

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end

/-! With the stronger opening no preliminary rotations are needed.
Apply the aperture directly to the five-stage exception set. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.FrostCount
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Source.Contact.Frost
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2000000
open scoped Classical
noncomputable section

def reject (B : Finset ℕ) := sources.filter fun x => x%3^8972 ∈ B
def kept (B : Finset ℕ) := sources.filter fun x => x%3^8972 ∉ B

def endCap : ℚ := 52/(100*2^762)

variable {B E : Finset ℕ}

theorem term (x : ℕ) (h : x∈kept B) : Terminal x :=
  source_iff.mp (mem_filter.mp h).1

theorem single (low : Small) (r : ℕ) :
    ∑ x ∈ reject B with x%3^8972 = r, ticket x ≤
      2^753*((190476:ℝ)/10^6/(3:ℝ)^8972) := by
  have ht (x : ℕ) (hx : x ∈ reject B) : Terminal x := source_iff.mp (mem_filter.mp hx).1
  have hu := Aperture.bound (reject B) r (fun x hx => (ht x hx).odd)
    (fun x hx => ⟨(ht x hx).high,(ht x hx).roof_lt⟩)
    (fun x hx => ((ht x hx).clocks low).2)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ)≤2^753))
  rw [mul_sum]
  exact sum_congr rfl fun x hx => ticket_eq (ht x (mem_filter.mp hx).1).odd.pos

theorem rejected (low : Small) (hb : Stage.fraction 8972 B ≤ endCap) :
    ∑ x ∈ reject B, ticket x ≤ (129:ℝ)/10^6 := by
  have he : 3 * (B.card:ℝ) / (2 * 3^8972) ≤ 52 / (100 * 2^762) := by
    unfold Stage.fraction endCap at hb
    have h := (Rat.cast_le (K:=ℝ)).mpr hb
    push_cast at h
    exact h
  have hf : ∀ x ∈ reject B, x%3^8972 ∈ B := fun _ hx => (mem_filter.mp hx).2
  rw [← sum_fiberwise_of_maps_to (g:=fun x => x%3^8972) hf]
  refine (sum_le_sum (fun r _ => single (B:=B) low r)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he
    (by positivity : (0:ℝ)≤2^753*(126984/10^6))).trans (by norm_num))
  ring

theorem price (low : Small) (hh : 0.000150 ≤ ∑ y ∈ sources, ticket y)
    (hb : Stage.fraction 8972 B ≤ endCap) :
    1 ≤ (2:ℚ)^771*mass (kept B) := by
  have h : (∑ x ∈ reject B, ticket x) + (∑ x ∈ kept B, ticket x) =
      ∑ x ∈ sources, ticket x := sum_filter_add_sum_filter_not sources
        (fun x => x%3^8972 ∈ B) ticket
  have hu : ∑ x ∈ kept B, ticket x ≤ (2:ℝ)^755*1.04*mass (kept B) := by
    rw [mass,Rat.cast_sum,mul_sum]
    apply sum_le_sum
    intro x hx
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    exact ticket_cap (term x hx)
  have hr : 1 ≤ (2:ℝ)^771*mass (kept B) := by linarith only [h,hu,hh,rejected low hb]
  exact_mod_cast hr

#print axioms rejected
#print axioms price
end
end CollatzLocal.Narrow.DensityRoute.Port.FrostCount
end
