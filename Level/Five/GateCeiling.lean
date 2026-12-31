module

public import Level.Five.GatePaceBottom
import all Level.Five.PassageEscape
import CollatzPosDens.Maps.CollatzOfInverse

/-!
# A fixed ceiling and ordinary first entry

One start avoiding an entire initial segment forces a positive proportion
of odd starts to avoid that segment. The predecessors used here have a
prescribed minimum, so early crossings are excluded.
-/

@[expose] public section
namespace CollatzLocal.Ceiling

open CollatzPosDens CollatzPosDens.Level.FixedTime
open Passage Gate Finset Filter Topology

variable {x y M b : ℕ}

def Lands (M x : ℕ) := ∃ i : ℕ, collatz^[i] x < M

theorem normal (hx : Odd x) (i : ℕ) :
    0 < collatz^[i] x ∧ ∃ j, collatzAccel^[j] x = oddPart (collatz^[i] x) := by
  induction i with
  | zero => exact ⟨hx.pos, 0, (oddPart_of_odd hx).symm⟩
  | succ i ih =>
    obtain ⟨hp,j,he⟩ := ih
    rw [Function.iterate_succ_apply']
    generalize collatz^[i] x = z at *
    by_cases hz : z % 2 = 0
    · have hd : 2 * (z / 2) = z := by omega
      rw [collatz, ite_eq_left hz]
      refine ⟨by omega, j, he.trans ?_⟩
      exact (congrArg oddPart hd.symm).trans (oddPart_two_mul (by omega))
    · rw [collatz, ite_eq_right hz]
      refine ⟨by omega, j+1, ?_⟩
      rw [Function.iterate_succ_apply', he, oddPart_of_odd (Nat.odd_iff.mpr (by omega)),
        collatzAccel_eq_oddPart]

theorem stays (hy : Odd y) (hm : Minimum b y) (hb : M ≤ b) : ¬ Lands M y := by
  rintro ⟨i,hi⟩
  obtain ⟨_,j,hj⟩ := normal hy i
  have h := (hb.trans (hm.2 j)).trans_eq hj
  exact hi.not_ge (h.trans (Nat.div_le_self _ _))

theorem bottom (hx : 0 < x) (h : ¬ Lands M x) :
    ∃ b, M ≤ b ∧ b ≤ 2 * x ∧ Bottom b := by
  obtain ⟨k, y, hy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨i, hi, hb⟩ := future_bottom hy
  refine ⟨_, ?_, hi.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))), hb⟩
  obtain ⟨l, _, hl⟩ := lift_time hy (i + 1)
  by_contra! hlt
  apply h
  exact ⟨l+k, by rwa [Function.iterate_add_apply, collatz_iterate_two_pow_mul, hl]⟩

open Classical in
theorem many_misses (hx : 0 < x) (h : ¬ Lands M x) {N : ℕ}
    (hn : 2 ^ (4269617743 : ℕ) * (2 * x) ≤ N) :
    N ≤ 2 ^ (3746232315 : ℕ) * (2 * x) *
      #{y ∈ range N | N < 3 * y ∧ Odd y ∧ ¬ Lands M y} := by
  obtain ⟨b, hb, he, hm⟩ := bottom hx h
  obtain ⟨A,ha,hi,hc⟩ := atom hm ((Nat.mul_le_mul_left _ he).trans hn)
  refine hc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ he) (card_le_card ?_))
  intro y hy
  obtain ⟨hl,hu,ho⟩ := mem_band.mp (ha hy)
  exact mem_filter.mpr ⟨mem_range.mpr hu, hl, ho, stays ho (hi y hy) hb⟩

open Descent Pace

open Classical in
/-- For any one fixed finite ceiling, the exceptional fraction cannot
tend to zero unless there are no positive exceptions. -/
theorem fixed_ceiling (M : ℕ)
    (ht : Tendsto (fun N : ℕ =>
      ((#{y ∈ range N | ∃ i : ℕ, collatz^[i] y < M}) : ℝ) / N) atTop (𝓝 1)) :
    ∀ x : ℕ, 0 < x → ∃ i : ℕ, collatz^[i] x < M := by
  intro x hx
  by_contra h
  let K : ℕ := 2 ^ (3746232315 : ℕ) * (2 * x)
  have hlim := (tendsto_const_nhds (x := (1:ℝ)) |>.sub ht).const_mul (K : ℝ)
  have hh : (1 : ℝ) ≤ (K : ℝ) * (1 - 1) := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      eventually_ge_atTop (2 ^ (4269617743 : ℕ) * (2 * x))] with N hn hN
    let A := (range N).filter (Lands M)
    let B := (range N).filter (fun y => ¬Lands M y)
    have hs : A.card + B.card = N := by
      simpa only [card_range] using card_filter_add_card_filter_not (s := range N) (Lands M)
    have hb : N ≤ K * B.card := by
      apply (many_misses hx h hN).trans
      refine Nat.mul_le_mul_left _ (card_le_card ?_)
      intro y hy
      obtain ⟨hg,_,_,hv⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hg,hv⟩
    change 1 ≤ (K : ℝ) * (1 - (A.card : ℝ) / N)
    have hp : 0 < (N : ℝ) := by exact_mod_cast hn
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hp.ne', one_mul]
    have he : (A.card : ℝ) + B.card = N := by exact_mod_cast hs
    rw [show (N : ℝ) - A.card = B.card by linarith only [he]]
    exact_mod_cast hb
  rw [sub_self, mul_zero] at hh
  exact zero_lt_one.not_ge hh

open Classical in
/-- Up to 2^640 it suffices to establish density one on any single fixed
arithmetic progression. -/
theorem on_progression {u r M : ℕ} (hr : r < u) (hm : M ≤ 2 ^ 640)
    (ht : Tendsto (fun N : ℕ =>
      ((#{i ∈ range N | ∃ j : ℕ, collatz^[j] (u * i + r) < M}) : ℝ) / N) atTop (𝓝 1)) :
    ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatz^[j] x < M := by
  have hs : Stable (Lands M) := stable_visit (G := fun y => y < M) (by intro y hy; omega)
  obtain ⟨p,hp⟩ := stable_density hs
  have he : p = 1 := tendsto_nhds_unique (lanes hs hp u r hr) ht
  subst p
  apply fixed_ceiling
  simpa only [one_mul, add_zero, Lands] using lanes hs hp 1 0 (by decide)

#print axioms many_misses
#print axioms fixed_ceiling
#print axioms on_progression

end CollatzLocal.Ceiling
end
