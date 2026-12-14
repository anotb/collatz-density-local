module

public import Level.Count.Comparison.ErrorChain
public import Level.Count.Comparison.ErrorPackReal
public import Level.Count.Comparison.ActiveCharges

/-!
# From the primitive transform bounds to the early comparison

The packed rows provide upward estimates for every term of the finite
renewal certificate. The only transform input is a bound at primitive
frequencies of the residual trit groups.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five ActiveEnergy

private theorem hit_check (c : ℕ) (hc : Coeff c) (d : ℕ) (hd : d ≤ height c) :
    HeadRow.hitP (2 ^ c) (height c) d ≤ (Batch.digit (hit c) d : ℝ) / 2 ^ 48 := by
  have ht : (Pack.packed c (height c)).t = hit c := by
    rcases hc with rfl | rfl | rfl
    · exact hit_two
    · exact hit_four
    · exact hit_twelve
  have he : (Pack.scale : ℝ) = 2 ^ 48 := by norm_num [Pack.scale]
  have h := Pack.hit_le hc.pos (height_bound c) hd
  simp only [Pack.readHead, ht, he] at h
  exact h

private theorem moment_increase {s n : ℕ} (hs : s ≤ n) (H : ℕ) (T : Finset BWord) (d : ℕ) :
    countMoment s H T d ≤ countMoment n H T d := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ?_) (by positivity)
  exact add_le_add_left (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hs) (by positivity)) _

private theorem price_energy (hp : MixedProfile) (a : Atom)
    (hb : (∑ d ∈ Icc a.l a.r,
      rate (a.m + 1 - d) * √(packedQ a.c a.H a.n d)) ≤ a.e / (2 : ℝ) ^ 60)
    (hc : Coeff a.c) (hh : a.H ≤ height a.c) (hr : a.r ≤ a.H) (hm : a.r < a.m)
    (q s : ℕ) (h₁ : a.m ≤ s) (h₂ : s ≤ a.n) (hq : s ≤ q)
    (T : Finset BWord) (ht : T ⊆ safeHeads (2 ^ a.c) a.H)
    (hi : ∀ w ∈ T, ones w ∈ Icc a.l a.r) :
    residueAvg q (fun x => detail a.m s (refHead q T) x ^ 2) ≤
      (a.e / (2 : ℝ) ^ 60) ^ 2 := by
  have hw (d : ℕ) (hd : d ∈ Icc a.l a.r) : d ≤ a.r := (mem_Icc.mp hd).2
  have hT : T ⊆ allWords a.H := fun _ hv => mem_allWords.mpr (mem_safeHeads.mp (ht hv)).1
  have hz (d : ℕ) (_ : d ∈ Icc a.l a.r) : 0 ≤ rate (a.m + 1 - d) := Real.sqrt_nonneg _
  have hband := ref_head_energy h₁ hq hT hi
    (fun d hd => (hw d hd).trans hm.le) hz
    (fun k hk _ d _ x hx => rate_upper hp (by omega : a.m + 1 - d ≤ k - d) x hx)
  refine hband.trans (pow_le_pow_left₀
    (sum_nonneg fun d hd => mul_nonneg (hz d hd) (Real.sqrt_nonneg _))
    (le_trans ?_ hb) _)
  refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (hz d hd)
  exact (moment_increase h₂ _ _ _).trans
    (Pack.moment_le hc.pos (hh.trans (height_bound _)) ((hw d hd).trans hr) ht _)

theorem verify (hp : MixedProfile) : Verify := by
  refine ⟨hit_check, ?_⟩
  intro i hi
  dsimp only
  intro hc hh hh' hl hr hm hw
  refine ⟨?_, price_energy hp (atom i) (ActiveEnergy.bound i hi) hc hh' hr hm⟩
  rw [charge]
  split
  · rename_i he
    obtain ⟨h₁,h₂,h₃⟩ := hw he
    rw [h₁, h₂]
    exact Pack.outside_window _ hh h₃
  · exact (Pack.omitted_le hc.pos (hh'.trans (height_bound _)) hl).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (ActiveEnergy.checked i hi).2) (by positivity))

open Active in
theorem priced_law (hp : MixedProfile) {V : ℕ → ℝ} (hv : Ledger V)
    {c j : ℕ} {E b : ℝ} (hc : c = 4 ∨ c = 12) (hj : j < 67)
    (h : Priced V c (curQ j) (nextQ j) (d (j + look j) - d j) E b) (S : ℕ) :
    BandBound (curQ j) (nextQ j) (law j (look j) (nextQ j) S) E (2 * b) :=
  priced_law_of_verify (verify hp) hv hc hj h S

end CollatzLocal.Narrow.Renew
end
