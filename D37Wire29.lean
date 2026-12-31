module
public import D37ClipLiteLift
public import D37CurvatureLiteAlong
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Single-row growth using one low bit at a time. The logarithmic
correction to the denominator pays for the loss in the discrete step. -/

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip
open Gauss Finset Real CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

namespace Wire
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def den (m : ℕ) : ℝ := m + 10 + log (m+1 : ℝ)
def amp (m : ℕ) := Real.sqrt (4 / den m)

theorem floor (m : ℕ) : (m:ℝ)+10 ≤ den m :=
  le_add_of_nonneg_right (Real.log_nonneg (by simp))

theorem pos (m : ℕ) : 0 < den m :=
  lt_of_lt_of_le (by positivity) (floor m)

theorem apos (m : ℕ) : 0 < amp m := Real.sqrt_pos.mpr (div_pos (by norm_num) (pos m))

theorem square (m : ℕ) : amp m ^ 2 = 4 / den m :=
  Real.sq_sqrt (div_nonneg (by norm_num) (pos m).le)

theorem advance (m : ℕ) : den m + 1 + 1/((m:ℝ)+2) ≤ den (m+1) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/(m+2) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have he : ((m:ℝ)+1)/(m+2)-1 = -1/(m+2) := by field_simp; ring
  rw [he,neg_div] at h
  unfold den
  push_cast
  rw [show (m:ℝ)+1+1=m+2 by ring]
  linarith only [h]

theorem step (m : ℕ) : amp (m+1)^2 ≤ amp m ^ 2*(1-amp m ^ 2/4) := by
  have hh : 1 ≤ (den m - 1) * (1/((m:ℝ)+2)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith only [floor m]
  have h := mul_le_mul_of_nonneg_left (advance m)
    (show 0 ≤ den m - 1 by linarith [floor m, Nat.cast_nonneg (α:=ℝ) m])
  have h₁ := pos m
  have h₂ := pos (m+1)
  rw [square,square]
  field_simp
  linarith only [hh,h]

theorem within {m : ℕ} (ht : m ≤ 3500) : den m ≤ m+23 := by
  have hl := Real.log_le_log (by positivity : (0:ℝ) < m+1)
    (show (m:ℝ)+1 ≤ 2^12 by exact_mod_cast (show m+1 ≤ 2^12 by omega))
  rw [Real.log_pow] at hl
  norm_num at hl
  unfold den
  linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem price {m v c : ℕ} (ht : m ≤ 3500) (hc : c^2*(m+23) ≤ (1024*v)^2) :
    (c:ℝ)/512 ≤ v*amp m := by
  have h : (c:ℝ)^2*(m+23) ≤ (1024*v)^2 := by exact_mod_cast hc
  have h' := (mul_le_mul_of_nonneg_left (within ht) (sq_nonneg (c:ℝ))).trans h
  have hm := pos m
  refine (sq_le_sq₀ (by positivity) (mul_nonneg (by positivity) (apos m).le)).mp ?_
  rw [mul_pow,square]
  field_simp
  linarith only [h']

/-- The already chosen bits are the suffix of the inverse word. -/
def Trace (q v t k H : ℕ) : Prop :=
  ∃ w : BWord, w.length=t ∧ ones w + k = v ∧ H = q*3^k*numerator w

def End (q v t H : ℕ) : Prop := ∃ k, Trace q v t k H

variable {q v t k H : ℕ}

theorem Trace.wait (h : Trace q v t k H) (m : ℕ) : Trace q v (t+m) k H := by
  induction m with
  | zero => exact h
  | succ m ih =>
    obtain ⟨w,hw,ho,hv⟩ := ih
    exact ⟨false::w,by simp [hw,Nat.add_assoc],by simpa [ones] using ho,hv⟩

theorem Trace.punch (h : Trace q v t (k+1) H) :
    Trace q v (t+1) k (H+2^t*(q*3^k)) := by
  obtain ⟨w,hw,ho,hv⟩ := h
  refine ⟨true::w,by simp [hw],?_,?_⟩
  · simp only [ones,List.count_cons_self] at ho ⊢
    omega
  rw [numerator,hw,hv,pow_succ]
  ring

theorem run (hq : Odd q) (m : ℕ) (h : Trace q v t k H) :
    Expands (shift ((k:ℝ)*amp m)) (range (2^m))
      (Bellman.Along (End q v (t+m)) t m H) := by
  induction m generalizing t k H with
  | zero =>
    apply Bellman.full
    intro x hx y hy
    rw [pow_zero] at hx hy
    exact ⟨H,⟨k,h⟩,by rw [show x=y by omega]⟩
  | succ m ih =>
    cases k with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact Bellman.idle ⟨0,h.wait _⟩
    | succ k =>
      have aux (n : ℕ) : ((1000*n:ℕ):ℝ)/1000 = n := by push_cast; ring
      have hq' : Odd (q*3^k) := hq.mul (Bellman.odd3 _)
      rw [← aux (k+1),Nat.add_comm m 1]
      refine liftOne (u:=q*3^k) (m:=m) (a:=1000*k) (r:=1000*(k+1)) hq'
        (by omega) (apos _) (apos _) (by rw [Nat.add_comm 1 m]; exact step m) ?_ ?_
      · intro i _
        rw [aux]
        apply Bellman.join (K:=H) (by rfl)
        rw [← Nat.add_assoc t 1 m]
        exact ih (h.wait 1)
      · intro i _ j _ e
        rw [aux]
        apply Bellman.join (Bellman.displaced (n:=1) (H:=H) (t:=t) e)
        rw [← Nat.add_assoc t 1 m]
        exact ih h.punch

theorem radius (m v : ℕ) : Radius m v ((v:ℝ)*amp m) := by
  intro q hq
  have h : Trace q v 0 v 0 := ⟨[],rfl,by simp [ones],by simp [numerator]⟩
  have g := run hq m h
  rw [Nat.zero_add] at g
  apply g.mono
  rintro i _ j _ ⟨K,⟨k,w,hw,ho,hK⟩,he⟩
  refine ⟨w,hw,by omega,?_⟩
  rw [show v-ones w=k by omega,← hK]
  simpa only [pow_zero,one_mul,zero_add,add_comm K i] using he

#print axioms step
#print axioms radius
end Wire

theorem wire29 {m v c : ℕ} (_hm : 0<m) (ht : m ≤ 3500)
    (hc : c^2*(m+23) ≤ (1024*v)^2) : Radius m v ((c:ℝ)/512) :=
  thin (Wire.price ht hc) (Wire.radius m v)

#print axioms wire29
end CollatzLocal.Narrow.DensityRoute.Port.Clip
end
end
