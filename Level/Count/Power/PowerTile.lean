module

public import Level.Count.Power.PowerLimited
public import Level.Count.Power.PowerJets
import Level.Dyadic.Center

/-!
# A scalar comparison on a rectangle of depths and skips

The binomial error is evaluated at the lower endpoint of prefix length.
The other three charges use the upper endpoint. Integer division rounds
each comparison upward before their sum is compared with one.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset Five Five.Marked Orbit
noncomputable section

namespace PowerTile

def scale : ℕ := 1000000000

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

def unitCost (n : ℕ) : ℝ := (n : ℝ) / scale

def ratio (n d : ℕ) : ℕ := n / d + 1

theorem ratio_bound {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (n : ℝ) / d ≤ (ratio n d : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (show n / d < ratio n d from Nat.lt_succ_self _)).le

def binom (n j : ℕ) : ℕ :=
  if j ≤ n then n.factorial / (j.factorial * (n-j).factorial) else 0

theorem binom_eq (n j : ℕ) : binom n j = n.choose j := by
  rw [binom]
  split
  next h => exact (Nat.choose_eq_factorial_div_factorial h).symm
  next h => exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def tail (A n j : ℕ) : ℕ :=
  ratio (scale * A * (j + 1) * binom n j) ((2 * j + 1 - n) * 2 ^ n)

theorem tail_upper {n j : ℕ} (h : n < 2 * j + 1) (A : ℕ) :
    (A : ℝ) * powerTailCost n j ≤ unitCost (tail A n j) := by
  rw [unitCost,le_div_iff₀ scale_pos,tail]
  have hd : 0 < 2 * j + 1 - n := by omega
  refine le_trans (le_of_eq ?_) (ratio_bound (by positivity) _)
  rw [binom_eq, powerTailCost,powerRatio,Swap.p]
  push_cast
  ring

def phase (A D M k j : ℕ) : ℕ :=
  let b := 2 * j + 1 - k
  ratio (scale * A * binom k j * (11 * M * 3 ^ j * b * D + 7 * 2 ^ k * (k - j)))
    (2 ^ k * (7 * 2 ^ k * b * D))

theorem phase_upper {D M k j : ℕ} (hD : 0 < D) (hj : j ≤ k) (hk : k < 2 * j + 1) (A : ℕ) :
    (A : ℝ) * powerStopCost D M k j ≤ unitCost (phase A D M k j) := by
  have hd : 0 < 2 * j + 1 - k := by omega
  have h₁ : (0 : ℝ) < ((2 * j + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have h₂ : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have he : powerRatio k j - 1 = ((k - j : ℕ) : ℝ) / ((2 * j + 1 - k : ℕ) : ℝ) := by
    rw [powerRatio,div_sub_one h₁.ne', Nat.cast_sub hj, Nat.cast_sub hk.le]
    push_cast
    ring
  rw [unitCost,le_div_iff₀ scale_pos]
  dsimp only [phase]
  refine le_trans (le_of_eq ?_) (ratio_bound (by positivity) _)
  rw [binom_eq,powerStopCost,powerDrift,Swap.p,he]
  push_cast
  field_simp
  ring

def tilt : ℝ := 1075 / 1000

def speedNum (z : ℕ) : ℕ := 2075 * (1075000 + z ^ 2)

def speedDen : ℕ := 4000 * 1075000

theorem speed_eq (i : ℕ) :
    orbitTilt tilt (slopeR i) = (speedNum (slope i) : ℝ) / speedDen := by
  rw [orbitTilt,tilt,slopeR,speedNum,speedDen]
  push_cast
  ring

theorem speed_one (i : ℕ) : 1 ≤ orbitTilt tilt (slopeR i) := by
  have h : 1000 ≤ slope i := by unfold slope; split_ifs <;> decide
  rw [speed_eq,le_div_iff₀ (by norm_num [speedDen]),one_mul]
  exact_mod_cast (show speedDen ≤ speedNum (slope i) from
    le_trans (by decide : speedDen ≤ speedNum 1000)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_left h _) _)))

def source (a A i : ℕ) : ℝ := ((A : ℝ) / (offset i * slopeR i ^ a)) ^ 2

def charge (A a K v i : ℕ) : ℕ :=
  ratio (scale ^ 2 * A ^ 2 * (1000 ^ a) ^ 2 * v * speedNum (slope i) ^ K)
    (offset i ^ 2 * (slope i ^ a) ^ 2 * priceDen * speedDen ^ K)

theorem charge_upper (A a K v i : ℕ) :
    source a A i * ((v : ℝ) / priceDen) * orbitTilt tilt (slopeR i) ^ K ≤
      (charge A a K v i : ℝ) / (scale : ℝ) ^ 2 := by
  have ho := offset_pos i
  have hz : 0 < slope i := by unfold slope; split_ifs <;> decide
  have hp : 0 < priceDen := by decide
  have hd : 0 < speedDen := by decide
  rw [le_div_iff₀ (pow_pos scale_pos _),charge]
  refine le_trans (le_of_eq ?_) (ratio_bound (by positivity) _)
  rw [speed_eq,source,slopeR]
  push_cast
  rw [div_pow (_ : ℝ) _ K, div_pow (_ : ℝ) _ a]
  field_simp

structure Block where
  M : ℕ
  w : ℕ → ℕ
  c : ℕ → ℕ
  v : ℕ → ℕ

def Block.test (B : Block) : Bool :=
  decide (16 ≤ B.M ∧ B.M ≤ 400) && weightsTest B.w B.c &&
    Swap.checkRange (fun i => momentTest B.M B.w (slope i) (B.v i)) 0 4

structure Fee where
  M : ℕ
  v : ℕ → ℕ

def Block.fee (B : Block) : Fee := ⟨B.M,B.v⟩

def Fee.Ready (F : Fee) : Prop :=
  16 ≤ F.M ∧ F.M ≤ 400 ∧ ∃ W : ℕ → ℝ, OrbitWeights 15 energy W ∧
    ∀ i ∈ range 4, orbitMoment F.M W (slopeR i) ≤ (F.v i : ℝ) / priceDen

theorem Block.sound {B : Block} (h : B.test = true) : B.fee.Ready := by
  rw [Block.test,Bool.and_eq_true,Bool.and_eq_true] at h
  have hm : 16 ≤ B.M ∧ B.M ≤ 400 := of_decide_eq_true h.1.1
  refine ⟨hm.1,hm.2,weights B.w,weights_of_test h.1.2,?_⟩
  intro i hi
  have hv : momentTest B.M B.w (slope i) (B.v i) = true :=
    Swap.checkRange_sound (n := i) h.2 (Nat.zero_le i) (mem_range.mp hi)
  exact moment_of_test (z := slope i) (v := B.v i) (w := B.w) hm.1 hv

structure Cell where
  a : ℕ
  b : ℕ
  lo : ℕ
  hi : ℕ
  A : ℕ
  t : ℕ
  D : ℕ
  j : ℕ
  H : ℕ

def Cell.k (C : Cell) (F : Fee) := C.lo + 16 - F.M

def Cell.K (C : Cell) (F : Fee) := C.hi + 16 - F.M

def Cell.threshold (C : Cell) := C.a - C.t + 1

def Cell.Guard (C : Cell) (F : Fee) : Prop :=
  F.M ≤ C.lo + 16 ∧ 0 < C.D ∧ 0 < C.t ∧ C.t < C.a ∧
  largeEnough C.b C.A ∧ smallEnough C.t C.D ∧
  C.j ≤ C.k F ∧ C.k F < 2 * C.j + 1 ∧ 5 * C.j ≤ 3 * (C.k F + 1) ∧
  C.K F < 2 * C.threshold + 1 ∧ C.hi + 16 < 2 * C.a + 1

instance (C : Cell) (F : Fee) : Decidable (C.Guard F) := by unfold Cell.Guard; infer_instance

def Cell.root (C : Cell) (F : Fee) : ℕ :=
  acc (fun i => charge C.A C.a (C.K F) (F.v i) i) 4

def Cell.total (C : Cell) (F : Fee) : ℕ :=
  C.H + phase C.A C.D F.M (C.k F) C.j + tail C.A (C.K F) C.threshold +
    tail C.A (C.hi + 16) C.a

def Cell.test (C : Cell) (F : Fee) : Bool :=
  decide (C.Guard F ∧ C.root F ≤ C.H ^ 2 ∧ C.total F < scale)

theorem Cell.root_bound {C : Cell} {F : Fee} (hr : C.root F ≤ C.H ^ 2) {k : ℕ} (hk : k ≤ C.K F) :
    √(∑ i ∈ range 4, source C.a C.A i * ((F.v i : ℝ) / priceDen) *
      orbitTilt tilt (slopeR i) ^ k) ≤ unitCost C.H := by
  refine Real.sqrt_le_iff.mpr ⟨by unfold unitCost; positivity,?_⟩
  rw [unitCost,div_pow]
  have hu := (Nat.cast_le (α := ℝ)).mpr hr
  rw [Nat.cast_pow] at hu
  refine le_trans ?_ (div_le_div_of_nonneg_right hu (sq_nonneg _))
  rw [Cell.root,acc_eq,Nat.cast_sum,sum_div]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (charge_upper _ _ _ _ _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (speed_one _) hk)
    (mul_nonneg (sq_nonneg _) (by positivity))

open CollatzPosDens
variable {s u : ℕ} {x : ResidueGroup s} {a : ℤ} {P : ℝ}

structure Price (s : ℕ) (P : ℝ) : Prop where
  hs : 329 ≤ s
  ht : s < 1158
  hp : 0 ≤ P
  hu : P ≤ mixedWeight s
  past : ∀ d, d < s → PowerAt d (mixedWeight d)
  peak : ∀ y : ResidueGroup s, IsUnit y → P * ‖refLawDft s y‖ ≤ 1

theorem Price.normalized (p : Price s P) (hx : IsUnit x) (k j : ℕ) (hj : j < s) :
    P * price s k j x unmarked ≤ mixedWeight s / mixedWeight (s - j) := by
  rw [unmarked_price k hj]
  by_cases hz : j = 0
  · subst j
    conv => rhs; rw [Nat.sub_zero,div_self (mixedWeight_pos _).ne']
    exact p.peak _ ((unit_shift hx k).map _)
  have he := p.past (s - j) (by omega) (residueReduction (Nat.sub_le s j) (x * 2⁻¹ ^ k))
    ((unit_shift hx k).map _)
  exact (mul_le_mul p.hu he (norm_nonneg _) (mixedWeight_pos _).le).trans_eq
    (by rw [← mul_div_assoc,mul_one])

theorem Price.short (p : Price s P) (hx : IsUnit x)
    (hu : u ≤ 323) (he : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    P * ‖refLawDft s x‖ < 1 := by
  rw [← dft_one]
  have hp : P ≤ 30000000 := p.hu.trans
    ((mixed_high p.hs).le.trans (unmarked_cap p.hs p.ht))
  refine limited_skip p.hs hu he ha hb unmarked_bounded p.hp hp ?_
  intro k j hj
  have hs := p.hs
  exact (p.normalized hx k j (by omega)).trans
    ((div_le_iff₀ (mixedWeight_pos _)).mpr (mixed_growth p.hs hj))

theorem Price.regular (p : Price s P) (hx : IsUnit x) {C : Cell} (ha : C.a ≤ s)
    (hb : s ≤ C.b) (hu : largeEnough C.b C.A) (k j : ℕ) (hj : j < s) :
    (P * price s k j x unmarked) ^ 2 ≤
      ∑ i ∈ range 4, source C.a C.A i * (slopeR i ^ 2) ^ j := by
  obtain ⟨i, hi, hbase⟩ := mixed_geom (s - j)
  have hz : 0 < slopeR i := zero_lt_one.trans_le (slopeR_one i)
  have ho : (0 : ℝ) < offset i := Nat.cast_pos.mpr (offset_pos i)
  have h : P * price s k j x unmarked ≤ (C.A : ℝ) / (offset i * slopeR i ^ C.a) *
      slopeR i ^ j := by
    refine (p.normalized hx _ _ hj).trans ?_
    refine (div_le_div₀ (Nat.cast_nonneg C.A) (hu.upper p.hs hb) (by positivity) hbase).trans ?_
    have he : (C.A : ℝ) / (offset i * slopeR i ^ (s - j)) =
        (C.A : ℝ) / (offset i * slopeR i ^ s) * slopeR i ^ j := by
      conv => rhs; rw [show s = s - j + j by omega,pow_add]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (slopeR_one i) ha) ho.le)) (by positivity)
  have hval := pow_le_pow_left₀ (mul_nonneg p.hp (by unfold price; split <;> positivity)) h 2
  rw [mul_pow ((C.A : ℝ) / (offset i * slopeR i ^ C.a)) (slopeR i ^ j),
    ← pow_mul (slopeR i) j 2,mul_comm j 2,pow_mul (slopeR i) 2 j] at hval
  exact hval.trans (single_le_sum (f := fun r => source C.a C.A r * (slopeR r ^ 2) ^ j)
    (fun r _ => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) _)) hi)

def Cell.Inside (C : Cell) (s u : ℕ) : Prop :=
  C.a ≤ s ∧ s ≤ C.b ∧ C.lo ≤ u ∧ u ≤ C.hi

theorem Cell.sound {C : Cell} {F : Fee} (h : C.test F = true) (hF : F.Ready)
    (hn : OrbitBound 15 400 energy) (p : Price s P) (hx : IsUnit x)
    (hc : C.Inside s u) (he : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    P * ‖refLawDft s x‖ < 1 := by
  have ht : C.Guard F ∧ C.root F ≤ C.H ^ 2 ∧ C.total F < scale := of_decide_eq_true h
  obtain ⟨⟨hm,hd,ht',hta,hu,hl,hj,hj',hj'',hk',ha'⟩,hr,ht⟩ := ht
  obtain ⟨hm₁,hm₂,W,hw,hv⟩ := hF
  obtain ⟨ha₀,hb₀,hu₀,hu₁⟩ := hc
  let k := u + 16 - F.M
  have hk : k + F.M = u + 16 := by dsimp only [k]; omega
  have hk₀ : C.k F ≤ k := by unfold Cell.k; omega
  have hk₁ : k ≤ C.K F := by unfold Cell.K; omega
  have hd' : (0 : ℝ) < C.D := Nat.cast_pos.mpr hd
  have hP : P ≤ (C.A : ℝ) := p.hu.trans (hu.upper p.hs hb₀)
  have hT : C.threshold ≤ s := by unfold Cell.threshold; omega
  have hs : C.t < s := hta.trans_le ha₀
  have hstop (i : ℕ) (_ : i ≤ k) (hi : i < C.threshold) :
      price s k i x unmarked ≤ 1 / (C.D : ℝ) := by
    rw [unmarked_price k (by omega : i < s)]
    unfold Cell.threshold at hi
    have hd'' : C.t ≤ s - i := by omega
    exact ((p.past C.t hs).mono hd'' _ ((unit_shift hx k).map _)).trans
      (one_div_le_one_div_of_le hd' (hl.lower le_rfl))
  rw [← dft_one]
  refine (orbit_bound (hn.mono hm₂) hw hm₁ hk he ha hb unmarked_bounded p.hp
    (c := source C.a C.A) (v := fun i => (F.v i : ℝ) / priceDen) (z := slopeR)
    (fun i (_ : i ∈ range 4) => sq_nonneg _) hv (fun _ _ => by positivity)
    (p.regular hx ha₀ hb₀ hu _) hT hd' (by norm_num [tilt] : 0 < tilt) hstop).trans_lt ?_
  have hp₁ : P * avg k (powerStop C.D F.M k) ≤ unitCost (phase C.A C.D F.M (C.k F) C.j) := by
    refine le_trans ?_ (phase_upper hd hj hj' _)
    refine mul_le_mul hP ((powerStop_anti _ _ hk₀).trans (powerStop_upper hd' hj hj' hj''))
      (avg_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
    unfold powerStop powerDrift
    exact le_min (by positivity) (by positivity)
  have hp₂ : P * avg k (powerDrop C.threshold) ≤ unitCost (tail C.A (C.K F) C.threshold) := by
    refine le_trans ?_ (tail_upper hk' _)
    exact mul_le_mul hP ((powerDrop_mono le_rfl hk₁).trans (powerDrop_upper _ _ hk'))
      (avg_nonneg fun _ _ => powerDrop_nonneg _ _) (Nat.cast_nonneg _)
  have hp₃ : P * avg (k + F.M) (powerDrop s) ≤ unitCost (tail C.A (C.hi + 16) C.a) := by
    refine le_trans ?_ (tail_upper ha' _)
    exact mul_le_mul hP ((powerDrop_mono ha₀ (by omega : k + F.M ≤ C.hi + 16)).trans
      (powerDrop_upper _ _ ha')) (avg_nonneg fun _ _ => powerDrop_nonneg _ _) (Nat.cast_nonneg _)
  refine (add_le_add (add_le_add (add_le_add (Cell.root_bound hr hk₁) hp₁) hp₂) hp₃).trans_lt ?_
  simp only [unitCost,← add_div,← Nat.cast_add]
  rw [div_lt_one scale_pos]
  exact_mod_cast ht

def Defended (a b lo hi : ℕ) : Prop :=
  ∀ s u : ℕ, a ≤ s → s ≤ b → lo ≤ u → u ≤ hi → 200 * (u + 1) < 317 * s →
    ∃ (F : Fee) (C : Cell), F.Ready ∧ C.test F = true ∧ C.Inside s u

def Covers (C : Cell) (a b lo hi : ℕ) : Prop :=
  C.a ≤ max a (200 * (lo + 1) / 317 + 1) ∧ b ≤ C.b ∧ C.lo ≤ lo ∧
    min hi ((317 * b - 1) / 200 - 1) ≤ C.hi

instance (C : Cell) (a b lo hi : ℕ) : Decidable (Covers C a b lo hi) := by
  unfold Covers
  infer_instance

theorem empty {a b lo hi : ℕ} (h : b < a ∨ hi < lo ∨ 317 * b ≤ 200 * (lo + 1)) :
    Defended a b lo hi := by
  intro s u hs hs' hu hu' hsu
  omega

theorem leaf {a b lo hi : ℕ} {F : Fee} (hf : F.Ready) (C : Cell)
    (h : C.test F = true ∧ Covers C a b lo hi) : Defended a b lo hi := by
  intro s u hs hs' hu hu' hsu
  refine ⟨F,C,hf,h.1,?_⟩
  have h₁ := h.2
  unfold Covers at h₁
  unfold Cell.Inside
  omega

theorem splitDepth {a b lo hi : ℕ} (t : ℕ) (left : Defended a t lo hi)
    (right : Defended (t + 1) b lo hi) : Defended a b lo hi := by
  intro s u hs hs' hu hu' hsu
  rcases le_or_gt s t with ht | ht
  · exact left _ _ hs ht hu hu' hsu
  exact right _ _ ht hs' hu hu' hsu

theorem splitSkip {a b lo hi : ℕ} (t : ℕ) (left : Defended a b lo t)
    (right : Defended a b (t + 1) hi) : Defended a b lo hi := by
  intro s u hs hs' hu hu' hsu
  rcases le_or_gt u t with ht | ht
  · exact left _ _ hs hs' hu ht hsu
  exact right _ _ hs hs' ht hu' hsu

def Grid : Prop := Defended 329 1157 324 1832

theorem Price.discount (p : Price s P) (hx : IsUnit x)
    (grid : Grid) (hen : OrbitBound 15 400 energy) : P * ‖refLawDft s x‖ < 1 := by
  have hs := p.hs
  have ht := p.ht
  obtain ⟨v,a,ha,hb,_,_,he⟩ := Binary.center (by omega) x hx
  have hy := (Swap.s0_le_iff.mp (Swap.s0_centered (by omega : 15 ≤ s) ha hb)).2
  rcases le_or_gt v 323 with hv | hv
  · exact p.short hx hv he ha hb
  obtain ⟨F,C,hF,hC,hi⟩ := grid s v hs (by omega) hv (by omega) hy
  exact Cell.sound hC hF hen p hx hi he ha hb

def Early : Prop := ∀ d ≤ 190, PowerAt d (mixedWeight d)

theorem finite_of_early (h : Early) (grid : Grid) (hen : OrbitBound 15 400 energy) :
    FiniteProfile := by
  intro s ht
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases le_or_gt s 190 with hl | hl
    · exact h s hl
    rcases lt_or_ge s 329 with hm | hm
    · have he : mixedWeight s = mixedWeight 190 := by
        rw [mixed_flat (by omega) (by omega),mixed_flat (by decide : 190 ≤ 190) (by decide)]
      rw [he]
      exact (h 190 le_rfl).mono hl.le
    intro x hx
    let f (u : (ResidueGroup s)ˣ) := ‖refLawDft s (u : ResidueGroup s)‖
    obtain ⟨w, -, hw⟩ := exists_max_image univ f univ_nonempty
    have bound (y : ResidueGroup s) (hy : IsUnit y) : ‖refLawDft s y‖ ≤ f w := by
      obtain ⟨v, rfl⟩ := hy
      exact hw v (mem_univ _)
    apply (bound _ hx).trans
    by_contra! bad
    have hp := mixedWeight_pos s
    have hf : 0 < f w := lt_trans (one_div_pos.mpr hp) bad
    have hP : Price s (1 / f w) := by
      refine ⟨hm,ht,(one_div_pos.mpr hf).le,?_,?_,?_⟩
      · rw [div_le_iff₀ hf,mul_comm]
        exact ((div_lt_iff₀ hp).mp bad).le
      · intro d hd
        exact ih _ hd (by omega)
      intro y hy
      exact (mul_le_mul_of_nonneg_left (bound y hy) (one_div_pos.mpr hf).le).trans_eq
        (one_div_mul_cancel hf.ne')
    have hlt := hP.discount w.isUnit grid hen
    change 1 / f w * f w < 1 at hlt
    rw [one_div_mul_cancel hf.ne'] at hlt
    exact lt_irrefl _ hlt

theorem mixed_of_early (h : Early) (grid : Grid) (hE : OrbitTests) : MixedProfile :=
  (finite_of_early h grid hE.bound).extend

end PowerTile
end
end CollatzLocal.Narrow
end
