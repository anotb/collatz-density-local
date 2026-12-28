module
public import D37AnchorCore
public import Level.Five.GateNarrowForecastClockLaw
public import D37AnchorRaw
public import D37AnchorCdf0
public import D37AnchorCdf1
public import D37AnchorCdf2
public import D37AnchorCdf3
public import D37AnchorCdf4
public import D37AnchorCdf5
public import D37AnchorCdf6

/-! A strict binomial cumulative probability is a low part of (B+1)^n,
reduced modulo B−1. The two rounded thresholds are used on opposite sides. -/
@[expose] public section
namespace CollatzLocal.Narrow.Anchor
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open DensityRoute.Port DensityRoute.Port.Seed.Fluctuation
open _root_.CollatzLocal.AnchorRaw
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option exponentiation.threshold 7000
variable {r n i : ℕ} {k : Fin 8}

theorem schedule_ok : ∀ r < 7,
    lefts r = mesh (65+r) ∧ rights r = mesh (65+r+1) ∧ rights r = lefts r + 28 ∧
    AnchorRaw.heads r = 616+stop (65+r+1) ∧ AnchorRaw.heads r ≤ 2665 ∧ rights r + 1461 ≤ AnchorRaw.heads r + 800 ∧
    0 < heights r ∧ 1000*(3*2^65*3^rights r)*bound (65+r+1) ≤ heights r * 2^AnchorRaw.heads r ∧
    0 < offers r ∧ offers r ≤ 1100 := by decide +kernel

theorem clocks_ok : ∀ k : Fin 8, dates k.val = (Calendar.first k).date ∧
    lows k.val = (Calendar.first k).low := by decide +kernel

theorem range_ok : ∀ r < 7, ∀ k : Fin 8, dates k.val - AnchorRaw.heads r ≤ 700 := by decide +kernel

theorem all_fair (hr : r < 7) (k : Fin 8) : honest r k.val := by
  interval_cases r <;> fin_cases k
  · exact fair0_0
  · exact fair0_1
  · exact fair0_2
  · exact fair0_3
  · exact fair0_4
  · exact fair0_5
  · exact fair0_6
  · exact fair0_7
  · exact fair1_0
  · exact fair1_1
  · exact fair1_2
  · exact fair1_3
  · exact fair1_4
  · exact fair1_5
  · exact fair1_6
  · exact fair1_7
  · exact fair2_0
  · exact fair2_1
  · exact fair2_2
  · exact fair2_3
  · exact fair2_4
  · exact fair2_5
  · exact fair2_6
  · exact fair2_7
  · exact fair3_0
  · exact fair3_1
  · exact fair3_2
  · exact fair3_3
  · exact fair3_4
  · exact fair3_5
  · exact fair3_6
  · exact fair3_7
  · exact fair4_0
  · exact fair4_1
  · exact fair4_2
  · exact fair4_3
  · exact fair4_4
  · exact fair4_5
  · exact fair4_6
  · exact fair4_7
  · exact fair5_0
  · exact fair5_1
  · exact fair5_2
  · exact fair5_3
  · exact fair5_4
  · exact fair5_5
  · exact fair5_6
  · exact fair5_7
  · exact fair6_0
  · exact fair6_1
  · exact fair6_2
  · exact fair6_3
  · exact fair6_4
  · exact fair6_5
  · exact fair6_6
  · exact fair6_7

def short (n b : ℕ) := (allWords n).filter fun w => ones w < b

theorem below_card (hn : n ≤ 700) (b : ℕ) : below n b = (short n b).card := by
  let B : ℕ := 2^768
  have hu : (allWords n).card < B-1 := by
    rw [card_allWords]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn)
      (by decide +kernel)
  have he : (B+1)^n % B^b = Calendar.Digits.code B (short n b) ones := by
    have h := Calendar.Digits.low (A:=allWords n) (f:=fun _ => 1)
      (show 1 ≤ B by decide +kernel) (by simpa using hu.trans_le (Nat.sub_le _ _)) ones b
    simpa only [one_mul,Calendar.Digits.bits,Calendar.Digits.code,short] using h
  have hl := Calendar.Digits.mass_code (show 1 < B by decide +kernel)
    ((card_filter_le _ _).trans_lt hu : (short n b).card < B-1) ones
  rw [below,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  exact congrArg (·%(B-1)) he |>.trans hl

theorem below_probability (hn : n ≤ 700) (b : ℕ) :
    1 - waitAvg b (finishBy n) 0 = (below n (min b (n+1)):ℝ)/2^n := by
  rw [waitAvg_complement,below_card hn]
  have he : short n (min b (n+1)) = short n b := by
    ext v
    simp only [short,mem_filter]
    apply and_congr_right
    intro hv
    have hh : ones v ≤ v.length := List.count_le_length
    rw [mem_allWords.mp hv] at hh
    omega
  rw [he,bmass,div_eq_mul_inv,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun w hw => by rw [mem_allWords.mp (mem_filter.mp hw).1]

theorem floor_bound {a u n : ℕ} (he : u = (a*S) >>> n) :
    (u:ℝ)/S ≤ (a:ℝ)/2^n ∧ (a:ℝ)/2^n ≤ ((u:ℝ)+1)/S := by
  rw [Nat.shiftRight_eq_div_pow] at he
  have hp : 0 < (S : ℝ) := by unfold S; positivity
  rw [div_le_div_iff₀ hp (by positivity),div_le_div_iff₀ (by positivity) hp]
  subst u
  constructor
  · exact_mod_cast Nat.div_mul_le_self (a*S) (2^n)
  exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^n)).mp
    (Nat.lt_succ_self (a*S/2^n)) |>.le

theorem fair_bound (hr : r < 7) (k : Fin 8) (b : ℕ) :
    (prob r k.val b:ℝ)/S ≤ 1-waitAvg b (finishBy (dates k.val - AnchorRaw.heads r)) 0 ∧
    1-waitAvg b (finishBy (dates k.val - AnchorRaw.heads r)) 0 ≤ ((prob r k.val b:ℝ)+1)/S := by
  rw [below_probability (range_ok r hr k)]
  apply floor_bound
  have he := all_fair hr k (min b (dates k.val-AnchorRaw.heads r+1)) (by omega)
  simpa only [prob,min_assoc,min_self] using he

theorem fair_small (hr : r < 7) (k : Fin 8) (b : ℕ) :
    min (waitAvg b (finishBy (dates k.val-AnchorRaw.heads r)) 0)
      (1-waitAvg b (finishBy (dates k.val-AnchorRaw.heads r)) 0) ≤
      ((min (prob r k.val b+1) (S-prob r k.val b):ℕ):ℝ) / S := by
  have hp : 0 < (S : ℝ) := by unfold S; positivity
  obtain ⟨hl,hu⟩ := fair_bound hr k b
  have hn := ((finishBy_test (dates k.val-AnchorRaw.heads r)).avg b 0).1
  have ht : (prob r k.val b:ℝ) ≤ S := by
    have he : (prob r k.val b:ℝ)/S ≤ 1 := by linarith only [hl,hn]
    exact (div_le_one hp).mp he
  rw [Nat.cast_min,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by exact_mod_cast ht : prob r k.val b ≤ S),
    le_div_iff₀ hp]
  refine le_min ((le_div_iff₀ hp).mp (le_trans (min_le_right _ _) hu)) ?_
  rw [← le_div_iff₀ hp]
  refine le_trans (min_le_left _ _) ?_
  rw [sub_div,div_self hp.ne']
  linarith only [hl]

theorem mass_exact (r i : ℕ) (k : Fin 8) :
    let n := dates k.val-AnchorRaw.heads r
    let x := lows k.val-i
    let y := lows k.val+90-i
    bmass (endings (AnchorRaw.heads r) i k) =
      (1-waitAvg y (finishBy n) 0) - (1-waitAvg x (finishBy n) 0) := by
  let n := dates k.val-AnchorRaw.heads r
  let x := lows k.val-i
  let y := lows k.val+90-i
  have he : short n y = short n x ∪ endings (AnchorRaw.heads r) i k := by
    ext v
    simp only [short,mem_filter,mem_union,endings,n,x,y,(clocks_ok k).1,(clocks_ok k).2]
    have := Hulls.first_width k
    rw [← and_or_left]
    apply and_congr_right
    intro _
    omega
  have hdis : Disjoint (short n x) (endings (AnchorRaw.heads r) i k) := by
    refine disjoint_left.mpr fun v hu hv => ?_
    have hh : ones v < (Calendar.first k).low-i := by
      rw [← (clocks_ok k).2]
      exact (mem_filter.mp hu).2
    have := (mem_filter.mp hv).2.1
    omega
  change _ = (1-waitAvg y (finishBy n) 0) - (1-waitAvg x (finishBy n) 0)
  rw [waitAvg_complement,waitAvg_complement]
  change _ = bmass (short n y) - bmass (short n x)
  rw [he,bmass,bmass,bmass,sum_union hdis,add_sub_cancel_left]

theorem mass_bound (hr : r < 7) (i : ℕ) (k : Fin 8) :
    let x := lows k.val-i
    let y := lows k.val+90-i
    bmass (endings (AnchorRaw.heads r) i k) ≤ ((prob r k.val y+1-prob r k.val x:ℕ):ℝ)/S := by
  let x := lows k.val-i
  let y := lows k.val+90-i
  dsimp only
  rw [mass_exact]
  have hp : 0 < (S:ℝ) := by unfold S; positivity
  have h₁ := sub_le_sub (fair_bound hr k y).2 (fair_bound hr k x).1
  apply h₁.trans
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hp.le
  change _ ≤ ((prob r k.val y+1-prob r k.val x:ℕ):ℝ)
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add]
  rw [sub_le_iff_le_add,← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

#print axioms all_fair
#print axioms below_card
#print axioms fair_bound
#print axioms fair_small
#print axioms mass_exact
#print axioms mass_bound
end
end CollatzLocal.Narrow.Anchor
end
