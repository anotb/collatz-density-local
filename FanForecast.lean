module
public import FanForecastDecode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The single-letter decoder and its exact logarithmic price

For dates j≥s+2 each two-bit price is divided by the next singleton
price. Regrouping at equal dates instead leaves the startup band 1,…,s,
one singleton at the terminal date t, and a sum of pair increments.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Prefix
set_option maxHeartbeats 1500000

private def toll (s n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (min n s), f (j+1) 1) + (if s < n then f n 1 else 0) +
    ∑ j ∈ range (n-(s+1)), (f (s+2+j) 2 - f (s+2+j) 1)

private theorem advance (s n : ℕ) (f : ℕ → ℕ → ℝ) :
    toll s (n+1) f =
      (if s < n then f (n+1) 2 - f n 1 else f (n+1) 1) + toll s n f := by
  unfold toll
  by_cases h : s < n
  · rw [Nat.min_eq_right (show s ≤ n+1 by omega), Nat.min_eq_right h.le,
      ite_eq_left (show s < n+1 by omega), ite_eq_left h, ite_eq_left h,
      show n+1-(s+1) = n-(s+1)+1 by omega, sum_range_succ,
      show s+2+(n-(s+1)) = n+1 by omega]
    ring
  rw [ite_eq_right h, ite_eq_right h,
    show n+1-(s+1) = 0 by omega, show n-(s+1) = 0 by omega]
  by_cases h' : s < n+1
  · rw [Nat.min_eq_right (show s ≤ n+1 by omega), Nat.min_eq_right (show s ≤ n by omega),
      ite_eq_left h']
    ring
  rw [Nat.min_eq_left (show n+1 ≤ s by omega), Nat.min_eq_left (show n ≤ s by omega),
    ite_eq_right h',sum_range_succ]
  ring

private theorem log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : lg (a/b) = lg a - lg b := by
  rw [lg,Real.log_div ha.ne' hb.ne',sub_div]
  rfl

variable {A : Finset ℕ} {r : ℕ → ℕ} {Q : Bool → ℝ}
  {s x n l t : ℕ} {a : Item} {w : List Bool}

private theorem prefix_price (hQ : ∀ e, 0 < Q e) (hx : x ∈ A)
    (hw : w.length = t) (hn : n ≤ t) :
    lg (den A r Q x s (t-n) n (w.take n)) =
      toll s n (fun j d => lg (dateD A r Q x t w j d)) := by
  induction n with
  | zero => simp [den,toll,lg]
  | succ n ih =>
    have h1 : (w.take (n+1)).length = n+1 := by rw [List.length_take,hw]; omega
    have h0 : (w.take n).length = n := by rw [List.length_take,hw]; omega
    have ha := charge_pos (r:=r) (i:=t-(n+1)) (s:=s) hQ hx h1
    have hb := credit_pos (r:=r) (i:=t-n) (s:=s) hQ hx h0
    have hc := den_pos (r:=r) (i:=t-n) (s:=s) hQ hx h0
    rw [den,List.take_take,Nat.min_eq_left (show n ≤ n+1 by omega),
      show t-(n+1)+1 = t-n by omega, lg_mul (div_pos ha hb).ne' hc.ne',
      log_div ha hb, ih (by omega), advance]
    by_cases h : s < n
    · simp only [charge,credit,h,ite_eq_left,dateD,show n+1-2 = n-1 by omega]
    · have hlg : lg 1 = 0 := by simp [lg]
      simp only [charge,credit,ite_eq_right h,hlg,sub_zero,dateD,Nat.add_sub_cancel]

theorem lg_den (hQ : ∀ e, 0 < Q e) (hx : a.1 ∈ A) (hw : a.2.length = t) (hs : s < t) :
    lg (den A (code l t) Q a.1 s 0 t a.2) = reader l t A Q s a := by
  have h := prefix_price (r:=code l t) (s:=s) hQ hx hw (Nat.le_refl t)
  rw [Nat.sub_self, List.take_of_length_le hw.le, toll,
    Nat.min_eq_right hs.le,ite_eq_left hs] at h
  exact h

theorem lg_decode (hQ : ∀ e, 0 < Q e) (hx : a.1 ∈ A) (hw : a.2.length = t) (hs : s < t) :
    lg (decode l t A Q s a) =
      (t:ℝ) - lg (A.card : ℝ) + lg (qprod Q a.2) - reader l t A Q s a := by
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨_,hx⟩)
  have ht : 0 < (2:ℝ)^t := by positivity
  have hq := qprod_pos hQ a.2
  rw [decode, log_div (mul_pos (div_pos ht hA) hq) (den_pos hQ hx hw),
    lg_mul (div_pos ht hA).ne' hq.ne', log_div ht hA, lg_pow 2 t, lg_two, mul_one, lg_den hQ hx hw hs]

#print axioms lg_den
#print axioms lg_decode
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
