module
public import D37SlideBinom
public import D37SlideTime

/-! A maximum over dates replaces the pure time character. It includes
all dates at and before the terminal window, with a uniform bound beyond. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide
open Finset CollatzPosDens Five.Marked
noncomputable section
set_option maxHeartbeats 2200000

variable {s l H K : ℕ} {x : ResidueGroup s} {F : ℕ → ℕ → ℂ}

theorem Frame.discount (h : Frame x l H F) (g : Grid l x)
    {M : ℝ} (hm : 1 ≤ M) (hc : ∀ t j, j < s → ‖F t j‖ ≤ steepBound (s-j) * M) :
    ‖F 0 0‖ < steepBound s * M := by
  obtain ⟨r,δ,hr,hp,ht⟩ := g
  have hpos := zero_lt_one.trans_le hm
  refine lt_of_le_of_lt (h.skip r hr) ?_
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
    have hh := (h.move r j hjs.le).estimate A hA n hn hm h₁
    simp only [Nat.add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hcst hpos.le)
  next =>
    rw [one_mul]
    exact hc r j hjs

theorem Frame.near (h : Frame x l H F) (hc : ArcCover) (hw : Width K l)
    (hs : s ≤ K) (hx : IsUnit x) (u : ℕ) : ‖F u 0‖ ≤ steepBound s := by
  induction s using Nat.strong_induction_on generalizing F u with
  | h s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hp
    · refine (h.bound _ _ (by omega)).trans ?_
      norm_num [steepBound,gain,shortBound,localWeight,localSeed]
    have tail (t : ℕ) (ht : H < t) : ‖F t 0‖ ≤ steepBound s := h.tail t ht 0 hp
    by_cases hu : H < u
    · exact tail u hu
    obtain ⟨w, -, hwmax⟩ := exists_max_image (range (H+1)) (fun t => ‖F t 0‖)
      (nonempty_range_iff.mpr (by omega))
    refine (hwmax u (mem_range.mpr (by omega))).trans ?_
    by_contra! bad
    have hp' := steep_pos s
    let M := ‖F w 0‖ / steepBound s
    have hm : 1 ≤ M := (one_le_div hp').mpr bad.le
    have he : steepBound s * M = ‖F w 0‖ := by unfold M; field_simp
    have h₁ (t j : ℕ) (hj : j < s) : ‖F (w+t) (0+j)‖ ≤ steepBound (s-j)*M := by
      rw [zero_add]
      rcases Nat.eq_zero_or_pos j with rfl|hj'
      · rw [Nat.sub_zero,he]
        rcases le_or_gt (w+t) H with hl|hl
        · exact hwmax _ (mem_range.mpr (by omega))
        exact (tail _ hl).trans bad.le
      have hv := h.move 0 j hj.le
      have hy : IsUnit (gridFreq x 0 j) := (unit_shift hx 0).map _
      have hn := ih (s-j) (by omega) hv (by omega) hy (w+t)
      simp only [zero_add, Nat.add_zero] at hn
      exact hn.trans (le_mul_of_one_le_right (steep_pos _).le hm)
    have hy : IsUnit (gridFreq x w 0) := (unit_shift hx _).map _
    have hh := (h.move w 0 (Nat.zero_le _)).discount
      (certified hc hw hp hs hy) hm h₁
    simp only [Nat.add_zero,Nat.sub_zero,he] at hh
    exact lt_irrefl _ hh

theorem Frame.far (h : Frame x l H F) (hc : ArcCover) (hw : Width K l)
    (hs : K ≤ s) (hx : IsUnit x) (hz : ∀ t, H < t → ∀ j, F t j = 0) (u : ℕ) :
    ‖F u 0‖ ≤ steepBound K := by
  induction s, hs using Nat.le_induction generalizing F u with
  | base => exact h.near hc hw le_rfl hx u
  | succ s _ ih =>
    have outer (t : ℕ) (ht : H < t) : ‖F t 0‖ ≤ steepBound K := by
      rw [hz _ ht, norm_zero]
      exact (steep_pos _).le
    by_cases hu : H < u
    · exact outer u hu
    obtain ⟨w, -, hwmax⟩ := exists_max_image (range (H+1)) (fun t => ‖F t 0‖)
      (nonempty_range_iff.mpr (by omega))
    refine (hwmax u (mem_range.mpr (by omega))).trans ?_
    have ht := h.half w 0 (by omega)
    have hm : ‖F (w+1) 1‖ ≤ steepBound K := by
      have hy : IsUnit (gridFreq x 0 1) := (unit_shift hx _).map _
      have hb := ih (h.move 0 1 (by omega)) hy (fun t he j =>
        hz (0+t) (by omega) (1+j)) (w+1)
      simpa only [zero_add,Nat.add_zero] using hb
    rcases le_or_gt (w+1) H with hl|hl
    · linarith only [ht,hm,hwmax (w+1) (mem_range.mpr (by omega))]
    linarith only [ht,hm,outer (w+1) hl]

theorem Frame.window (h : Frame x l H F) (hc : ArcCover) (hw : Width K l)
    (hx : IsUnit x) (hz : ∀ t, H < t → ∀ j, F t j = 0) :
    ‖F 0 0‖ ≤ min 1 (steepBound (min s K)) := by
  refine le_min (h.bound 0 0 (by omega)) ?_
  rcases le_total s K with hs|hs
  · rw [min_eq_left hs]
    exact h.near hc hw hs hx 0
  rw [min_eq_right hs]
  exact h.far hc hw hs hx hz 0

#print axioms Frame.discount
#print axioms Frame.near
#print axioms Frame.far
#print axioms Frame.window
end
end CollatzLocal.Narrow.Slide
end
