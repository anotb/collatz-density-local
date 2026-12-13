module

public import Level.Descent.Density.Shape

/-! The last minimum on a finite prefix can be used again as a cut. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

variable {x i t p q r s d : ℕ}

theorem increase (hl : Low p q x t) (h : p * s ≤ r * q) (hq : 0 < q) :
    Low r s x t := by
  intro i hi
  have hk := hq
  apply Nat.le_of_mul_le_mul_left _ hk
  have he := Nat.mul_le_mul_left s (hl i hi)
  have hu := Nat.mul_le_mul_right (t-i) h
  rw [Nat.mul_sub,Nat.mul_sub] at hu
  have h1 := Nat.mul_le_mul_left (p*s) hi
  have h2 := Nat.mul_le_mul_left (r*q) hi
  have h3 : p*s*t-(p*s*i)+p*s*i = p*s*t := Nat.sub_add_cancel h1
  have h4 : r*q*t-(r*q*i)+r*q*i = r*q*t := Nat.sub_add_cancel h2
  nlinarith only [he,hu,h3,h4]

theorem extend (h : Low p q x i) (hd : Low p q (advance x i) d) :
    Low p q x (i + d) := by
  intro j hj
  rw [joint, mul_add, mul_add p]
  rcases le_total j i with hji|hji
  · have hh := hd 0 (Nat.zero_le _)
    simp only [oddCount,mul_zero,add_zero,zero_add] at hh
    have := h j hji
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hji
    rw [joint,mul_add,mul_add]
    have := hd k (by omega)
    omega

theorem choose_prefix (x n : ℕ) :
    ∃ d ≤ n, Low 27 43 x d ∧
      43 * oddCount x d + 27 * n ≤ 43 * oddCount x n + 27 * d := by
  let val (i : ℕ) : ℕ := 43 * oddCount x i + 27 * (n - i)
  have hn : n ∈ range (n + 1) := mem_range.mpr (by omega)
  obtain ⟨i,hi,hm⟩ := exists_min_image _ val ⟨_,hn⟩
  have hi' := mem_range.mp hi
  refine ⟨i,by omega,?_,?_⟩
  · intro j hj
    have := hm j (mem_range.mpr (by omega))
    unfold val at this
    omega
  · have := hm n hn
    unfold val at this
    omega

variable {R H : ℕ}

private theorem clock_log {j d : ℕ} (h : 2 ^ R * 2 ^ d ≤ 3 ^ j * 2 ^ H) :
    200 * (R + d) ≤ 317 * j + 200 * H := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm 200, pow_add 2 (317 * j), pow_mul, pow_add, mul_comm 200 H, pow_mul]
  refine (Nat.pow_le_pow_left h 200).trans ?_
  rw [mul_pow, pow_right_comm 3, pow_mul 2 H]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide +kernel) _)

theorem clock_cast {d : ℕ} (hx : x < 2 ^ H)
    (hz : 2 ^ R + 47 ≤ advance x d) (h : Low p q x d)
    (hs : 43 * p ≤ 27 * q) (hq : 0 < q) :
    200 * (R + d) ≤ 317 * oddCount x d + 200 * H := by
  have ha : (2 : ℝ) ^ R + 47 ≤ advance x d := by exact_mod_cast hz
  have hb : (x : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast hx.le
  have hc : (2 : ℝ) ^ R ≤ gain x d * 2 ^ H :=
    le_trans (by linarith only [ha, h.offset hs hq])
      (mul_le_mul_of_nonneg_left hb (gain_pos x d).le)
  rw [gain, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hc
  exact clock_log (by exact_mod_cast hc)

theorem next_rank {n h m : ℕ} (hx : x < 2 ^ (n + 1))
    (hy : 128 ≤ advance x d) (hl : Low 27 43 x d)
    (hc : 43 * oddCount x d + 27 * n ≤ 43 * oddCount x n + 27 * d)
    (he : 2 * oddCount x n ≤ n + h)
    (room : 159600 * n + 158500 * h + 400000 ≤ 200000 * m) :
    Nat.log 2 (advance x d) ≤ m := by
  have hr : 2 ^ (Nat.log 2 (advance x d) - 1) + 47 ≤ advance x d := by
    have hh := Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((show 2 ^ 7 ≤ 128 by decide).trans hy)
    have he := Nat.pow_log_le_self 2 (show advance x d ≠ 0 by omega)
    have hg : 47 ≤ (2:ℕ)^(Nat.log 2 (advance x d) - 1) :=
      (show 47 ≤ (2:ℕ)^6 by decide).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hh' : (2:ℕ)^Nat.log 2 (advance x d) =
        2 ^ (Nat.log 2 (advance x d)-1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have := clock_cast hx hr hl (by decide) (by decide)
  omega

end CollatzLocal.Descent.Record
end
