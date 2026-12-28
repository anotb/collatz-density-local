module
public import D37MeanBound

/-! Both ordinary and sparse count payments, including truncation on either end. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Settle
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000

theorem sparse_pay {n j u v m : ℕ} {p : ℕ → ℝ}
    (hcut : ∀ k, p (j+k) ≠ 0 → k ≤ u-j)
    (hv : (v:ℝ)/2^38 ≤ bin p n j)
    (hm : 0 < m) (hx : m ≤ v*(8192*(n+2-2*(u-j))-(u-j))/(8192*(n+2-2*(u-j)))) :
    Paid n j p ((m:ℝ)/2^38) := by
  let h := u-j
  let d := 8192*(n+2-2*h)
  change m ≤ v*(d-h)/d at hx
  have hh : h < d := by
    by_contra! ha
    rw [Nat.sub_eq_zero_of_le ha,Nat.mul_zero,Nat.zero_div] at hx
    omega
  have hd : 0 < d := by omega
  have hden : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have ht : 2*h < n+2 := by unfold d at hd; omega
  have he : (d:ℝ) = 8192*((n:ℝ)-2*h+2) := by
    unfold d
    rw [Nat.cast_mul,Nat.cast_sub ht.le]
    push_cast
    ring
  let e : ℝ := h / (d:ℝ)
  have he0 : 0 ≤ e := by unfold e; positivity
  have he1 : e ≤ 1 := (div_le_one hden).mpr (by exact_mod_cast hh.le)
  refine Or.inr (Or.inr ⟨e,he0,?_,?_⟩)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr he1))
    have ht' : (m:ℝ)*d ≤ (v:ℝ)*((d:ℝ)-h) := by
      rw [← Nat.cast_sub hh.le]
      exact_mod_cast (Nat.mul_le_mul_right _ hx).trans (Nat.div_mul_le_self _ d)
    unfold e
    field_simp
    linarith only [ht']
  intro k _ hk
  have kh : k ≤ h := hcut k hk
  have hh' : 2*(h:ℝ) < (n:ℝ)+2 := by exact_mod_cast ht
  have hk' : (k:ℝ) ≤ h := by exact_mod_cast kh
  have hv' : (h:ℝ) = 8192*e*((n:ℝ)-2*h+2) := by
    calc
      _ = e*d := (div_mul_cancel₀ (h:ℝ) hden.ne').symm
      _ = _ := by rw [he]; ring
  refine Or.inr ⟨by linarith only [hh',hk'],hk'.trans (hv'.le.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (by linarith only [hk']) (by positivity)

theorem terminal {u j : ℕ} (hu : u = 311 ∨ u = 314) (hj : 37 ≤ j) (hJ : j < 332) :
    Paid (616-stage j) j (trimPay 188 u (clock 616)) ((cash u j:ℝ)/2^38) := by
  by_cases h0 : cash u j = 0
  · exact Or.inl (by rw [h0,Nat.cast_zero,zero_div])
  have hpos := Nat.pos_of_ne_zero h0
  obtain ⟨h314,hx⟩ := test_cash hj hJ hu hpos
  let n := 616-stage j
  let p := trimPay 188 u (clock 616)
  let v := count u j n / 2^(n+10)
  have hlo : 148 ≤ stage j := stage_first.symm.le.trans (stage_mono hj)
  have hjt : j ≤ stage j := by
    rw [stage,← Nat.log2_eq_log_two]
    exact (show ∀ k < 332, k ≤ tick k by decide +kernel) j hJ
  have hn : n ≤ 468 := by unfold n; omega
  have hv : (v:ℝ)/2^38 ≤ bin p n j := count_lower u j n (by omega) hn (by unfold n; omega)
  have hcut (k : ℕ) (hk : p (j+k) ≠ 0) : k ≤ u-j := by
    unfold p trimPay at hk
    split at hk
    · omega
    exact (hk rfl).elim
  change Paid n j p _
  change cash u j ≤ offered u j n at hx
  simp only [offered] at hx
  rcases le_max_iff.mp hx with h|h
  · have hw : cash u j+2^26 ≤ v := by change cash u j ≤ v-2^26 at h; omega
    have hw' : (cash u j:ℝ)+2^26 ≤ v := by exact_mod_cast hw
    exact Or.inr (Or.inl (by linarith only [hw',hv]))
  split at h
  · next ht =>
    have hw : (cash u j:ℝ) ≤ v := by exact_mod_cast h
    exact Or.inr (Or.inr ⟨0, le_rfl, by linarith only [hw,hv],
      fun k _ hk => Or.inl ((hcut k hk).trans ht)⟩)
  exact sparse_pay hcut hv hpos h

theorem room : stage 332 = 616 := by rw [stage, ← Nat.log2_eq_log_two]; decide +kernel

#print axioms sparse_pay
#print axioms terminal
#print axioms room
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Settle
end
