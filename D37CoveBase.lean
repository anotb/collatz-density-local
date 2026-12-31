module
public import D37PassBase

/-! The moving family and the standalone fee use separate cardinality curves.
Only the moving curve must be strictly increasing. -/

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Cove
open Finset Real
open CollatzLocal.Narrow.DensityRoute.Port.Pass (Move digit pot rem fib fib_pos fib_sub
  center_sum crossDiff child_size child_count split_count total_diff total_cross digit_sum mass_pos
  pad raised pot_self cover pot_gap pad_mono raised_sum pot_zero)

variable {L C E B : Finset ℤ} {a b : ℕ} {u : ℤ}
variable {F G : ℕ → ℝ} {γ β R : ℝ}

structure Curve (F G : ℕ → ℝ) (n : ℕ) (γ β : ℝ) : Prop where
  slope : 0 ≤ γ
  unit : γ ≤ 1
  fee : 0 ≤ β
  zero : F 0 = 0
  pos : ∀ j : ℕ, j < 2^n → F j < F (j+1)
  dec : ∀ i j : ℕ, i ≤ j → j < 2^n → F (j+1) - F j ≤ F (i+1) - F i
  zero' : G 0 = 0
  dec' : ∀ i j : ℕ, i ≤ j → j < 2^n → G (j+1) - G j ≤ G (i+1) - G i
  support : ∀ j : ℕ, 0 < j → j ≤ 2^n →
    (1-γ) * log ((j : ℝ) / 2^n) - log (F j) ≤
      β * log 2 * (G j * 2^n / j - 1)

def Local (F G : ℕ → ℝ) (n : ℕ) (γ β : ℝ) : Prop :=
  ∀ {s : Finset ℤ} {A D : ℕ} {p q : ℤ → ℕ} {P H : ℝ}, s.card ≤ 2^n →
    (∀ i ∈ s, 0 < p i ∧ p i ≤ A) →
    (∀ i ∈ s, 0 < q i ∧ q i ≤ D) →
    0 < P → 0 < H → (∑ i ∈ s, (p i : ℝ)) = P →
    (2:ℝ)^n * (∑ t ∈ range D, F (s.filter fun i => t < q i).card) ≤ H →
    γ * ((n : ℝ) * log 2 + ∑ i ∈ s, ((p i : ℝ)/P) * log ((p i : ℝ)/P)) ≤
      (∑ i ∈ s, ((p i : ℝ)/P) * (log ((p i : ℝ)/P) - log ((q i : ℝ)/H))) +
        β * log 2 * (2^n * (∑ t ∈ range A, G (s.filter fun i => t < p i).card) / P - 1)

/-- A standalone fibre outside its own support contributes zero.
This estimate does not require a positive first increment of G. -/
theorem fibre_count (B : Finset ℤ) (a : ℕ) (S : Finset ℤ) :
    (∑ u ∈ S, ((fib B a u).card : ℝ)) ≤ B.card := by
  calc
    _ ≤ ∑ u ∈ S ∪ B.image (rem a), ((fib B a u).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; positivity)
    _ = _ := by
      rw [← split_count B a]
      symm
      apply sum_subset subset_union_right
      intro u _ hu
      have he : fib B a u = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hu (mem_image.mpr ⟨x,mem_filter.mp hx⟩)
      simp [he]

theorem local_step (hab : a ≤ b) (hc : L.image (rem b) ⊆ C.image (rem b))
    (cv : Curve F G (b-a) γ β) (cen : Local F G (b-a) γ β)
    (many : Move L C E a b F) (single : Move L L B a b G)
    (hu : u ∈ L.image (rem a)) :
    γ * ((fib L a u).card * (((b-a:ℕ):ℝ) * log 2) + Pass.diff L L a b u) ≤
      Pass.diff L L a b u - crossDiff L C E a b u +
        β * log 2 * ((fib B a u).card - ((fib L a u).card:ℝ)) := by
  have h0 : 0 < F 1 := by simpa [cv.zero] using cv.pos 0 (by positivity)
  have hP := fib_pos hu
  have hH := fib_pos (many.out h0 hc hu)
  let s := (fib L a u).image (rem b)
  have hp (i) (hi : i ∈ s) := fib_pos (show i ∈ L.image (rem b) from image_mono _ fib_sub hi)
  have hq (i) (hi : i ∈ s) := fib_pos (hc (image_mono _ fib_sub hi))
  refine center_sum hp hq hP hH cv.fee (single.level hab hu L.card) ?_
  exact cen (child_size L u hab) (fun i hi => ⟨Nat.cast_pos.mp (hp _ hi),card_le_card fib_sub⟩)
    (fun i hi => ⟨Nat.cast_pos.mp (hq _ hi),card_le_card fib_sub⟩) hP hH (child_count L hab u)
    (many.level hab hu C.card)

theorem step_of_local (hL : L.Nonempty) (hab : a ≤ b)
    (hc : L.image (rem b) ⊆ C.image (rem b))
    (cv : Curve F G (b-a) γ β) (cen : Local F G (b-a) γ β)
    (many : Move L C E a b F) (single : Move L L B a b G)
    (bound : (B.card : ℝ) ≤ R * L.card) :
    γ * (∑ i ∈ Ico a b, digit L i) ≤ pot L E a - pot L C b + β * (R - 1) := by
  have h := sum_le_sum (s:=L.image (rem a)) fun u hu =>
    local_step hab hc cv cen many single hu
  have hs := fibre_count B a (L.image (rem a))
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_mul, split_count,
    total_diff L L hab, total_cross L C E hab] at h
  have h' := mul_le_mul_of_nonneg_left (hs.trans bound)
    (mul_nonneg cv.fee (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le)
  rw [digit_sum L hab]
  unfold pot
  apply (mul_le_mul_iff_right₀ (mass_pos hL)).mp
  rw [mul_left_comm, mul_add, mul_div_cancel₀ _ (mass_pos hL).ne', mul_add ((L.card:ℝ) * log 2), mul_sub ((L.card:ℝ) * log 2),
    mul_div_cancel₀ _ (mass_pos hL).ne', mul_div_cancel₀ _ (mass_pos hL).ne']
  linarith only [h,h']

#print axioms step_of_local

inductive Trip {α : Type} (L : Finset ℤ) (m : ℕ) (a b : α → ℕ)
    (γ fee : α → ℝ) : List α → ℕ → Finset ℤ → Prop
  | nil : Trip L m a b γ fee [] m L
  | cons {j : α} {ps : List α} {t : ℕ} {C E B : Finset ℤ} {β R : ℝ} {F G : ℕ → ℝ}
      (before : Trip L m a b γ fee ps t C) (order : a j ≤ b j) (gap : b j ≤ t)
      (cv : Curve F G (b j - a j) (γ j) β)
      (many : Move L C E (a j) (b j) F) (single : Move L L B (a j) (b j) G)
      (count : (B.card : ℝ) ≤ R * L.card) (price : β * (R - 1) ≤ fee j) :
      Trip L m a b γ fee (j :: ps) (a j) E

variable {δ : ℝ} {m t : ℕ} {α : Type}
  {lo hi : α → ℕ} {rate fee : α → ℝ} {ps : List α}

theorem Trip.bound (cen : ∀ {F G : ℕ → ℝ} {n : ℕ} {γ β : ℝ},
      Curve F G n γ β → Local F G n γ β)
    (hL : L.Nonempty) (hδ : 0 ≤ δ) (r : Trip L m lo hi rate fee ps t E) :
    L.image (rem t) ⊆ E.image (rem t) ∧
    (ps.map (fun j => rate j * ∑ i ∈ Ico (lo j) (hi j), raised L δ i)).sum ≤
      pot L E t + pad δ t + (ps.map fee).sum := by
  induction r with
  | nil =>
    refine ⟨Subset.refl _,?_⟩
    simp only [List.map_nil, List.sum_nil, pot_self,zero_add,add_zero]
    unfold pad
    split <;> simp [hδ]
  | @cons j ps t C E B β R F G before order gap cv many single count price ih =>
    have hc := cover ih.1 gap
    have h0 : 0 < F 1 := by simpa [cv.zero] using cv.pos 0 (by positivity)
    refine ⟨many.out h0 hc,?_⟩
    have h := step_of_local hL order hc cv (cen cv) many single count
    have hg := pot_gap hL gap ih.1
    have hr := mul_le_mul_of_nonneg_right cv.unit (sub_nonneg.mpr (pad_mono hδ order))
    simp only [List.map_cons, List.sum_cons]
    rw [raised_sum L δ order,mul_add]
    linarith only [h,hg,hr,price,ih.2,pad_mono hδ gap]

theorem passage_of_local (cen : ∀ {F G : ℕ → ℝ} {n : ℕ} {γ β : ℝ},
      Curve F G n γ β → Local F G n γ β)
    (hL : L.Nonempty) (hδ : 0 ≤ δ) (r : Trip L m lo hi rate fee ps t E) :
    (ps.map (fun j => rate j * ∑ i ∈ Ico (lo j) (hi j), raised L δ i)).sum ≤
      (log (E.card : ℝ) - log (L.card : ℝ)) / log 2 + δ + (ps.map fee).sum := by
  have h := Trip.bound cen hL hδ r
  have hp := pot_gap hL (Nat.zero_le t) h.1
  rw [pot_zero L E hL] at hp
  have hd := pad_mono hδ (Nat.zero_le t)
  rw [show pad δ 0 = δ from rfl] at hd
  linarith only [h.2,hp,hd]


#print axioms Trip.bound
#print axioms passage_of_local
end CollatzLocal.Narrow.DensityRoute.Port.Cove
end
end
