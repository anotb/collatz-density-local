module
public import D37SpanTime
public import D37SpanPush

/-! Strict contraction at any maximum still far enough from the deadline.
On its last dates only a tilted tail comparison is needed. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide.Cut
open Finset CollatzPosDens Five.Marked
noncomputable section
set_option maxHeartbeats 2500000
variable {s H : ℕ} {x : ResidueGroup s} {F : ℕ → ℕ → ℂ}

theorem Live.discount (h : Live x H F) (g : Grid x) (hs : s ≤ 176) (hH : span s ≤ H)
    {M : ℝ} (hm : 1 ≤ M) (hc : ∀ t j, j < s → ‖F t j‖ ≤ steepBound (s-j) * M) :
    ‖F 0 0‖ < steepBound s * M := by
  obtain ⟨r,δ,hr,hr',hp,ht⟩ := g
  have hpos := zero_lt_one.trans_le hm
  refine lt_of_le_of_lt (h.skip r hr (hr'.trans hH)) ?_
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hp hpos)
  rw [gridPrice,sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hjr := mem_range_succ_iff.mp hj
  have hjs := hjr.trans_lt hr
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split
  next he =>
    obtain ⟨n,A,hn,hA,hcst⟩ := ht j hjr he
    have h₁ : ∀ t k, k < s-j → ‖F (r+t) (j+k)‖ ≤ steepBound (s-j-k)*M := by
      intro t k hk
      rw [Nat.sub_sub]
      exact hc _ _ (by omega)
    have hn' : n ≤ s-j+118 := by unfold span at hn;omega
    have hh := (h.move r j hjs.le).estimate A hA n hn' (by omega) hm h₁
    simp only [Nat.add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hcst hpos.le)
  next =>
    rw [one_mul]
    exact hc r j hjs

def slack (s : ℕ) := if s ≤ 176 then span s else 0

def Final (s H : ℕ) (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ t j, j < s → H ≤ t + slack (s-j) → ‖F t j‖ ≤ steepBound (min (s-j) 176)

theorem Live.peak (h : Live x H F) (hc : ArcCover) (hx : IsUnit x)
    (hz : Final s H F) (u : ℕ) : ‖F u 0‖ ≤ steepBound (min s 176) := by
  induction s using Nat.strong_induction_on generalizing F u with
  | h s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hp
    · refine (h.bound _ _ (by omega)).trans ?_
      norm_num [steepBound,gain,shortBound,localWeight,localSeed]
    have tail (t : ℕ) (ht : H ≤ t + slack s) :
        ‖F t 0‖ ≤ steepBound (min s 176) := hz t 0 hp ht
    by_cases hu : H ≤ u
    · exact tail u (by omega)
    obtain ⟨w, -, hwmax⟩ := exists_max_image (range (H+1)) (fun t => ‖F t 0‖)
      (nonempty_range_iff.mpr (by omega))
    refine (hwmax u (mem_range.mpr (by omega))).trans ?_
    rcases le_or_gt H (w + slack s) with he | he
    · exact tail w he
    have h₀ (j : ℕ) (hj : 0 < j) (hj' : j ≤ s) (t : ℕ) :
        ‖F t j‖ ≤ steepBound (min (s-j) 176) := by
      have hy : IsUnit (gridFreq x 0 j) := (unit_shift hx 0).map _
      have h' : Final (s-j) (H-0) (fun v k => F (0+v) (j+k)) := by
        intro v k hk ht
        rw [Nat.sub_sub] at ht ⊢
        exact hz _ _ (by omega) (by omega)
      simpa only [Nat.zero_add,Nat.add_zero] using
        ih (s-j) (by omega) (h.move 0 j hj') hy h' t
    rcases le_or_gt s 176 with hs|hs
    · rw [min_eq_left hs] at tail ⊢
      rw [slack,ite_eq_left hs] at he
      by_contra! bad
      have hp' := steep_pos s
      let M := ‖F w 0‖ / steepBound s
      have hm : 1 ≤ M := (one_le_div hp').mpr bad.le
      have eq : steepBound s * M = ‖F w 0‖ := by unfold M;field_simp
      have h₁ (t j : ℕ) (hj : j < s) : ‖F (w+t) (0+j)‖ ≤ steepBound (s-j)*M := by
        rw [zero_add]
        rcases Nat.eq_zero_or_pos j with rfl|hj'
        · rw [Nat.sub_zero,eq]
          rcases le_or_gt (w+t) H with hl|hl
          · exact hwmax _ (mem_range.mpr (by omega))
          exact (tail _ (by omega)).trans bad.le
        have hn := h₀ j hj' hj.le (w+t)
        rw [min_eq_left (by omega : s-j ≤ 176)] at hn
        exact hn.trans (le_mul_of_one_le_right (steep_pos _).le hm)
      have hy : IsUnit (gridFreq x w 0) := (unit_shift hx _).map _
      have hh := (h.move w 0 (Nat.zero_le _)).discount
        (certified hc hp hs hy) hs (by simp only [Nat.sub_zero];omega) hm h₁
      simp only [Nat.add_zero,Nat.sub_zero,eq] at hh
      exact lt_irrefl _ hh
    have ht := h.half w 0 (by omega) (by omega)
    have hm := h₀ 1 (by decide) hp (w+1)
    rw [min_eq_right (by omega : 176 ≤ s-1)] at hm
    rw [min_eq_right hs.le]
    linarith only [ht,hm,hwmax (w+1) (mem_range.mpr (by omega))]

#print axioms Live.discount
#print axioms Live.peak
end
end CollatzLocal.Narrow.Slide.Cut
end
