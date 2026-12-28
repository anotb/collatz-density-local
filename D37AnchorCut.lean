module
public import D37SlideFrame
public import Level.Five.GateNarrowSelectWindows
public import Level.Five.MarkedStreamCore

/-! A cutoff at a given count, expressed at the ambient frequency.
The digits above the tested count remain in the expectation. -/
@[expose] public section
namespace CollatzLocal.Narrow.Anchor
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

variable {q d n b : ℕ}

theorem unit_norm (x : ResidueGroup q) : ‖refLawDft q x‖ ≤ 1 := by
  rw [← dft_one]
  exact Bounded.norm_dft_le_one (fun _ => by simp) _ _

theorem origin (q : ℕ) : refLawDft q 0 = 1 := by
  have h := lawFT_zero (refDensity q)
  rw [lawFT, ← refLawDft_eq_refDensity, inv_mul_cancel_left₀ (pow_ne_zero q
    (by norm_num : (3 : ℂ) ≠ 0)),residueAvg_refDensity,Complex.ofReal_one] at h
  exact h

theorem full_step (x : ResidueGroup q) :
    2 * refLawDft q x = refLawDft q (x*2⁻¹) + fxChar q (-(x*2⁻¹))*refLawDft q (3*(x*2⁻¹)) := by
  cases q with
  | zero =>
    have h : ∀ y : ResidueGroup 0, y = 0 := by
      intro y
      apply ZMod.val_injective
      rw [ZMod.val_zero]
      have hz := ZMod.val_lt y
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz)
    simp [h x,origin]
    norm_num
  | succ q =>
    have hh := cut_step (q+1) q x (show Bounded (fun _ => (1:ℂ)) from fun _ => by simp)
    rw [show shift 1 (fun _ => (1:ℂ)) = (fun _ => 1) by rfl,
      ← pow_one (3:ResidueGroup (q+1)),core_reduce,dft_one] at hh
    rw [← pow_one (3:ResidueGroup (q+1)),refLawDft_three_pow_mul,
      ← dft_one (q+1) x,← dft_one (q+1) (x*2⁻¹)]
    exact hh

def tail (x : ResidueGroup q) (d t : ℕ) :=
  refLawDft q (3^d*(x*2⁻¹^t))

def gate (x : ResidueGroup q) (n d : ℕ) (t : ℕ) :=
  if t ≤ n then tail x d t else 0

def pulse (x : ResidueGroup q) (n d : ℕ) :=
  core q d x (gate x n d)

theorem gate_norm (x : ResidueGroup q) (n d : ℕ) : Bounded (gate x n d) := by
  intro t
  rw [gate]
  split
  · exact unit_norm _
  simp

theorem pulse_full (x : ResidueGroup q) (n : ℕ) : pulse x n 0 = refLawDft q x := by
  simp [pulse,gate,tail]

theorem pulse_empty (x : ResidueGroup q) (hd : 0 < d) : pulse x 0 d = 0 := by
  refine core_vanish q d x fun t ht => ?_
  rw [gate,ite_eq_right (by omega)]

theorem pulse_step (x : ResidueGroup q) (n d : ℕ) :
    2 * pulse x (n+1) d =
      pulse (x*2⁻¹) n d + fxChar q (-(x*2⁻¹)) * pulse (3*(x*2⁻¹)) n (d-1) := by
  cases d with
  | zero =>
    rw [Nat.zero_sub,pulse_full,pulse_full,pulse_full,full_step]
  | succ d =>
    have a : shift 1 (gate x (n+1) (d+1)) = gate (x*2⁻¹) n (d+1) := by
      funext t
      simp only [shift,gate,show 1+t≤n+1 ↔ t≤n by omega]
      simp only [tail,pow_add,pow_one,mul_assoc]
    have b (t : ℕ) : gate (x*2⁻¹) n (d+1) t = gate (3*(x*2⁻¹)) n d t := by
      simp only [gate,tail,pow_succ,mul_assoc]
    unfold pulse
    rw [cut_step q d x (gate_norm x (n+1) (d+1)),a,Nat.add_sub_cancel]
    rw [show gate (3*(x*2⁻¹)) n d = gate (x*2⁻¹) n (d+1) from (funext b).symm]

theorem pulse_reduce (x : ResidueGroup (q+b)) (n d : ℕ) :
    pulse (3^b*x) n d = pulse (residueReduction (Nat.le_add_right q b) x) n d := by
  have tg (t : ℕ) : tail (3^b*x) d t = tail (residueReduction (Nat.le_add_right q b) x) d t := by
    rw [tail,tail,mul_assoc (3^b) x,mul_left_comm (3^d),refLawDft_three_pow_mul,
      map_mul (residueReduction _),map_pow,map_ofNat,map_mul (residueReduction _),Slide.red_pow]
  unfold pulse core
  refine tsum_congr fun w => ?_
  rw [term,term,mul_left_comm _ (3^b),← mul_neg,fxChar_three_pow_mul,
    map_neg (residueReduction _),map_mul (residueReduction _),residueReduction_dyadicRed]
  simp only [gate,tg]

#print axioms full_step
#print axioms pulse_step
#print axioms pulse_reduce
end
end CollatzLocal.Narrow.Anchor
end
