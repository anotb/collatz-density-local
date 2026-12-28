module
public import D37NoiseFactor
public import D37NoiseRelay
public import D37NoiseScale

/-! A test on the remaining clock law alone suffices. The vectors below
can be joint bounds on several counts sharing one primitive frequency. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24576
set_option exponentiation.threshold 7000

variable {n a r : ℕ} {d : Datum}

theorem freq_high (ha : 37 < a) (han : a ≤ n) {ξ : ResidueGroup a} (hξ : IsUnit ξ) :
    (3:ResidueGroup n)^37 * freq n ξ ≠ 0 := by
  intro h
  have he : (3:ResidueGroup n)^37 * freq n ξ = (↑(3^(37+(n-a))*ξ.val : ℕ) : ResidueGroup n) := by
    rw [freq,← mul_assoc,← pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [he,ZMod.natCast_eq_zero_iff] at h
  have hd : 3^(37+(n-a)) * 3^(a-37) ∣ 3^(37+(n-a)) * ξ.val := by
    rw [← pow_add,show 37+(n-a)+(a-37) = n by omega]
    exact h
  rw [← isResidueUnit_iff_isUnit (by omega),isResidueUnit_iff] at hξ
  exact hξ (dvd_trans (dvd_pow_self 3 (by omega : a-37 ≠ 0))
    ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3^(37+(n-a)))).mp hd))

theorem centered_amp (ha : 37 < a) (han : a ≤ n) {ξ : ResidueGroup a} (hξ : IsUnit ξ)
    (d : Datum) (s i : ℕ) :
    errorAmp (centered d s n i) (freq n ξ) =
      ‖lawFT (density d s i n) (freq n ξ)‖ := by
  have h : (3:ResidueGroup n)^n * freq n ξ = 0 := by rw [three_pow_self_residueGroup,zero_mul]
  rw [errorAmp,centered,fxDft_detail (ha.le.trans han) le_rfl,
    ite_eq_left (And.intro (freq_high ha han hξ) h)]
  rfl

def Controls (P : Columns) (r : ℕ) : Prop :=
  ∀ a, mesh r < a → a ≤ mesh (r+1) → ∀ ξ : ResidueGroup a, IsUnit ξ →
    ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) →
    ∑ i ∈ range 1392, ‖wave (616+stop (r+1)) ξ i‖ * x i ≤ P.relay x

theorem controlled (hd : validCell d) (hr : r < steps) {P : Columns} (hp : Controls P r) :
    P.Peaks (mesh r) (mesh (r+1)) (live d (stop (r+1)))
      (centered d (stop (r+1)) (mesh (r+1))) := by
  obtain ⟨_,hq,hn,_,hs,_⟩ := schedule.2.2 r hr
  intro a hma han ξ hξ
  change ‖lawFT (live d (stop (r+1))) (freq 1560 ξ)‖ ≤ _
  rw [live_ft hd hs han hn]
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => ?_).trans
    (hp a hma han ξ hξ (fun i => errorAmp (centered d (stop (r+1)) (mesh (r+1)) i)
      (freq (mesh (r+1)) ξ)) (fun _ => norm_nonneg _)))
  rw [norm_mul,centered_amp (hq.trans_lt hma) han hξ,hd.1,mul_comm]

theorem bill_upper (hd : validCell d) (hr : r < steps) {P : Columns} (hp : Controls P r) :
    bill mesh (fun j => live d (stop j)) r ≤ P.toll (slicePrice d (r+1)) := by
  obtain ⟨hm,_,hn,_⟩ := schedule.2.2 r hr
  let e (i : ℕ) := slicePrice d (r+1) i / 3^37
  have hb := P.fourier hm.le hn _ _ e (controlled hd hr hp) (fun i _ => effective hd hr i)
  have hq : (fun i => (3:ℝ)^37 * e i) = slicePrice d (r+1) := by
    funext i
    exact mul_div_cancel₀ _ (by positivity : (3:ℝ)^37 ≠ 0)
  have ht := P.toll_scale e (by positivity : (0:ℝ) ≤ 3^37)
  rw [hq] at ht
  unfold bill variance native
  refine (slice_bound (by decide : 37 ≤ 1560) _ (fun _ => sq_nonneg _)).trans ?_
  rw [ht]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

def Priced (d : Datum) : Prop :=
  ∃ P : ℕ → Columns, (∀ r < steps, Controls (P r) r) ∧
    ∑ r ∈ range steps, (P r).toll (slicePrice d (r+1)) ≤ d.variance

theorem priced_noise {j : ℕ} (hj : j = 20 ∨ j = 21) (hp : Priced (datum j)) : Noise (datum j) := by
  obtain ⟨P,hc,hb⟩ := hp
  refine noise_of_bands (rows_checked j (by omega)) (budget_bands hj ?_)
  exact (sum_le_sum fun i hi => bill_upper (covers hj) (mem_range.mp hi)
    (hc i (mem_range.mp hi))).trans hb

#print axioms freq_high
#print axioms controlled
#print axioms bill_upper
#print axioms priced_noise
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
