module
public import D37DeltaIceWindTail
import all NearVariation
import all D37DeltaCrossWait
import all D37ForwardWait
import all D37Clock29Wait
import all ResetWait
import all Level.Five.GateNarrowForecastClockLaw

/-! Clock 14399 on a linear shortfall bound at date 93. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Air
open Wind (ratio ratio_lt ratio_pos cumulative)
open Finset CollatzPosDens.Level.FixedTime Five Fourth
open JointClock (Design finalMark final_test)
open Forward (x x_nonneg)
open JointClock.Near (avg_mono)
open Cross (center_mass weights)
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
variable {k n K S i : ℕ}

def design : Design := ⟨14399,27990,by decide,by decide,by decide⟩

noncomputable def edge (K S : ℕ) : ℝ := if 2*K ≤ S+14400 then 1 else 0

theorem edge_test (K : ℕ) : ForecastTest (edge K) := by
  intro n
  unfold edge
  split <;> norm_num

theorem edge_mono (K : ℕ) : Monotone (edge K) := by
  intro a b h
  unfold edge
  split_ifs <;> first | omega | norm_num


private theorem start_mark (hK : 300000 ≤ K) {a : ℕ} (ha : a ≤ 1348)
    (hS : 2*102753 + a ≤ S+14400) :
    1 - waitAvg (K-102753) (finishBy (2*(K-102753)-(a+1))) 0 ≤
      waitAvg (K-102753) (edge K) S := by
  let n := K-102753
  let L := 2*n-(a+1)
  have h₀ := Marked.geometric_total n
  change 1 - waitAvg n (finishBy L) 0 ≤ waitAvg n (edge K) S
  rw [waitAvg,waitAvg,← h₀.tsum_eq, ← h₀.summable.tsum_sub ((finishBy_test L).summable n 0)]
  refine (h₀.summable.sub ((finishBy_test L).summable n 0)).tsum_le_tsum (fun w => ?_)
    ((edge_test K).summable n S)
  have he : 1 - finishBy L (0+w.val.valSum) ≤ edge K (S+w.val.valSum) := by
    unfold finishBy edge L n
    split_ifs <;> first | omega | norm_num
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ ((2:ℝ)^w.val.valSum)⁻¹)]



theorem edge_shift {D : ℕ} (hk : D^2 ≤ 3*k+1) (hd : 0 < D) (t r : ℕ) :
    waitAvg (k+1) (edge K) (t+r) ≤ waitAvg (k+1) (edge K) t + (r:ℝ) / (2*D:ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hz := Smooth.add_atom (edge_test K) (edge_test K) hk hd (t+r+1) (t+r)
      (2*K - (t+r+1+14400)) (by
        intro i
        unfold edge Smooth.atom
        split_ifs <;> first | omega | norm_num)
    rw [← Nat.add_assoc,Nat.cast_succ,add_div]
    linarith only [hz,ih]


noncomputable def gain (K : ℕ) : ℝ := 1/2+200*x K

theorem cutoff (hK : 754500 ≤ K) : x K ≤ 1/807 := by
  apply one_div_le_one_div_of_le (by norm_num)
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (by omega : 807^2 ≤ K-102753)

theorem gain_low (K : ℕ) : 1/2 ≤ gain K := by
  unfold gain
  linarith only [x_nonneg K]

theorem gain_high (hK : 754500 ≤ K) : gain K ≤ 0.748 := by
  unfold gain
  linarith only [cutoff hK]

private theorem cof : 20000 * 100000000000 ≤ 279*(weights 1302114 776).2 := by decide +kernel

theorem ready (hK : 754500 ≤ K) (hs : 191882 ≤ S) :
    gain K ≤ waitAvg (K-102753) (edge K) S := by
  have hk : 1302114+1380 ≤ 2*(K-102753) := by omega
  have h := (center_mass (H:=20000) hk (by decide) (by decide : 776 ≤ 1348) cof).trans
      (start_mark (S := S) (K:=K) (by omega) (by decide : 776 ≤ 1348) (by omega))
  norm_num only [Nat.cast_ofNat] at h
  unfold gain x
  linarith only [h]

noncomputable def debt (K S : ℕ) : ℝ :=
  max 0 (1 - waitAvg (K-102753) (edge K) S / gain K)

theorem debt_test (K : ℕ) : ForecastTest (debt K) := by
  intro S
  have hn : 0 < gain K := by linarith only [gain_low K]
  refine ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ ?_)⟩
  exact div_nonneg (((edge_test K).avg _ _).1) hn.le

theorem debt_zero (hK : 754500 ≤ K) (hs : 191882 ≤ S) : debt K S = 0 := by
  have hn : 0 < gain K := by linarith only [gain_low K]
  exact max_eq_left (sub_nonpos.mpr ((one_le_div hn).mpr (ready hK hs)))

private theorem debt_move (hK : 754500 ≤ K) (S : ℕ) : debt K S ≤ debt K (S+1) + 0.00072 := by
  have hn : 0 < gain K := by linarith only [gain_low K]
  have hw := edge_shift (K:=K) (by omega : 1390^2 ≤ 3*(K-102754)+1)
    (by decide : 0<1390) S 1
  rw [show K-102754+1 = K-102753 by omega,Nat.cast_one,Nat.cast_ofNat] at hw
  have hp : (waitAvg (K-102753) (edge K) (S+1)-waitAvg (K-102753) (edge K) S)/gain K ≤ 0.00072 := by
    rw [div_le_iff₀ hn]
    linarith only [hw,gain_low K]
  rw [sub_div] at hp
  refine max_le (add_nonneg ((debt_test K) _).1 (by norm_num)) ?_
  refine le_trans ?_ (add_le_add_left (le_max_right _ _) (0.00072:ℝ))
  linarith only [hp]

private theorem debt_tick (hK : 754500 ≤ K) (S : ℕ) :
    waitAvg 14730 (debt K) S ≤ waitAvg 14730 (debt K) (S+1) +
      0.00072 * waitAvg 14730 (finishBy (191881-S)) 0 := by
  have ht := debt_test K
  have hh := finishBy_test (191881-S)
  rw [waitAvg,waitAvg,waitAvg,← tsum_mul_left,
    ← (ht.summable _ (S+1)).tsum_add ((hh.summable _ 0).mul_left _)]
  refine (ht.summable _ S).tsum_le_tsum (fun w => ?_)
    ((ht.summable _ (S+1)).add ((hh.summable _ 0).mul_left _))
  have hu (i : ℕ) : debt K (S+i) ≤ debt K (S+1+i) + 0.00072*finishBy (191881-S) (0+i) := by
    unfold finishBy
    split
    · rw [mul_one,show S+1+i=S+i+1 by omega]
      exact debt_move hK _
    rw [mul_zero,add_zero,debt_zero hK (by omega : 191882 ≤ S+i)]
    exact (ht _).1
  convert mul_le_mul_of_nonneg_left (hu w.val.valSum)
    (by positivity : (0:ℝ) ≤ ((2:ℝ)^w.val.valSum)⁻¹) using 1
  ring

noncomputable def charge (S : ℕ) : ℝ := 0.0000562 * ratio^(S-162942)

theorem paid (hK : 754500 ≤ K) (hs : 162942 ≤ S) :
    waitAvg 14730 (debt K) S ≤ charge S := by
  have done (i : ℕ) (hi : 191882 ≤ i) : waitAvg 14730 (debt K) i ≤ charge i := by
    have he (s : ℕ) : debt K (i+s) = 0 := debt_zero hK (by omega)
    have hr := ratio_pos
    simp only [waitAvg,he,mul_zero,tsum_zero,charge]
    positivity
  rcases le_total 191882 S with h|h
  · exact done S h
  revert hs
  refine Nat.decreasingInduction (motive:=fun j _ =>
    162942 ≤ j → waitAvg 14730 (debt K) j ≤ charge j) ?_ (fun _ => done _ le_rfl) h
  intro j hj ih hlow
  have hf := cumulative (by omega : 191881-j ≤ 28939)
  rw [show 28939-(191881-j)=j-162942 by omega] at hf
  have ht := (debt_tick hK j).trans (add_le_add (ih (by omega))
    (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 0.00072)))
  refine ht.trans ?_
  rw [charge,charge,show j+1-162942=j-162942+1 by omega,pow_succ]
  have hp := pow_nonneg ratio_pos.le (j-162942)
  unfold ratio at hp ⊢
  linarith only [hp]

theorem gain_apply (K S : ℕ) :
    gain K * (1-debt K S) ≤ waitAvg (K-102753) (edge K) S := by
  have hn : 0 < gain K := by linarith only [gain_low K]
  rw [mul_comm,← le_div_iff₀ hn]
  exact sub_le_comm.mp (show 1-waitAvg (K-102753) (edge K) S/gain K ≤ debt K S from le_max_right _ _)

#print axioms paid

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Air
end
