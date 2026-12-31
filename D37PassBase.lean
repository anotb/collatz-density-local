module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-! Binary prefix entropy and the conditional fibre potential. -/

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real

def rem (a : ℕ) (x : ℤ) := x % (2^a : ℤ)

def fib (C : Finset ℤ) (a : ℕ) (u : ℤ) := C.filter (fun z => rem a z = u)

def score (L C : Finset ℤ) (a : ℕ) : ℝ :=
  ∑ z ∈ L, log ((fib C a (rem a z)).card : ℝ)

def digit (L : Finset ℤ) (i : ℕ) : ℝ :=
  1 - (score L L i - score L L (i+1)) / (L.card * log 2)

def pot (L C : Finset ℤ) (a : ℕ) : ℝ :=
  (score L C a - score L L a) / (L.card * log 2)

variable {L C E : Finset ℤ} {a b : ℕ} {u v : ℤ}

theorem rem_rem (hab : a ≤ b) (z : ℤ) : rem a (rem b z) = rem a z :=
  Int.emod_emod_of_dvd z (pow_dvd_pow 2 hab)

theorem fib_pos (h : u ∈ C.image (rem a)) : 0 < ((fib C a u).card : ℝ) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact_mod_cast card_pos.mpr (show (fib C a (rem a z)).Nonempty from
    ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩)

theorem fib_sub : fib C a u ⊆ C := filter_subset _ _

theorem lower (hab : a ≤ b) (h : v ∈ (fib L a u).image (rem b)) : rem a v = u := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact (rem_rem hab _).trans (mem_filter.mp hz).2

theorem fib_fib (hab : a ≤ b) (h : rem a v = u) :
    fib (fib C a u) b v = fib C b v := by
  ext z
  simp only [fib, mem_filter]
  exact ⟨fun g => ⟨g.1.1,g.2⟩, fun g => ⟨⟨g.1,by rw [← rem_rem hab z,g.2,h]⟩,g.2⟩⟩

theorem split (L : Finset ℤ) (a : ℕ) (f : ℤ → ℝ) :
    ∑ u ∈ L.image (rem a), ∑ z ∈ fib L a u, f z = ∑ z ∈ L, f z :=
  sum_fiberwise_of_maps_to (g := rem a) (fun _ hz => mem_image_of_mem _ hz) f

theorem split_const (L : Finset ℤ) (a : ℕ) (f : ℤ → ℝ) :
    ∑ u ∈ L.image (rem a), (fib L a u).card * f u = ∑ z ∈ L, f (rem a z) := by
  rw [← split L a]
  apply sum_congr rfl
  intro u hu
  calc
    _ = ∑ _z ∈ fib L a u, f u := by simp
    _ = _ := sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

theorem split_count (L : Finset ℤ) (a : ℕ) :
    ∑ u ∈ L.image (rem a), ((fib L a u).card : ℝ) = L.card := by
  simpa using split_const L a (fun _ => 1)

theorem child_count (L : Finset ℤ) (hab : a ≤ b) (u : ℤ) :
    ∑ v ∈ (fib L a u).image (rem b), ((fib L b v).card : ℝ) = (fib L a u).card := by
  rw [← split_count (fib L a u) b]
  exact sum_congr rfl fun v hv => by rw [fib_fib hab (lower hab hv)]

def diff (L C : Finset ℤ) (a b : ℕ) (u : ℤ) : ℝ :=
  ∑ v ∈ (fib L a u).image (rem b), (fib L b v).card *
    (log ((fib C b v).card : ℝ) - log ((fib C a u).card : ℝ))

theorem total_diff (L C : Finset ℤ) (hab : a ≤ b) :
    ∑ u ∈ L.image (rem a), diff L C a b u = score L C b - score L C a := by
  unfold score
  rw [← sum_sub_distrib, ← split L a]
  apply sum_congr rfl
  intro u hu
  unfold diff
  let f v := log ((fib C b v).card : ℝ) - log ((fib C a u).card : ℝ)
  refine Eq.trans ?_ ((split_const (fib L a u) b f).trans ?_)
  · exact sum_congr rfl fun v hv => by rw [fib_fib hab (lower hab hv)]
  · exact sum_congr rfl fun z hz => by simp only [f,(mem_filter.mp hz).2]

theorem mass_pos (hL : L.Nonempty) : 0 < (L.card : ℝ) * log 2 := by
  exact mul_pos (by exact_mod_cast card_pos.mpr hL) (log_pos (by norm_num))

theorem split_div {ι : Type} (s : Finset ι) (f : ι → ℝ) (x : ℝ) :
    (∑ i ∈ s, f i) / x = ∑ i ∈ s, f i / x := by simp only [div_eq_mul_inv, sum_mul]

theorem digit_sum (L : Finset ℤ) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, digit L i =
      ((b-a : ℕ) : ℝ) + (score L L b - score L L a) / (L.card * log 2) := by
  simp only [digit, sum_sub_distrib, ← split_div, sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Ico]
  have aux := sum_Ico_sub (score L L) hab
  rw [sum_sub_distrib] at aux
  rw [← aux]
  ring

theorem score_zero (L C : Finset ℤ) : score L C 0 = L.card * log (C.card : ℝ) := by
  simp [score,fib,rem]

theorem pot_zero (L C : Finset ℤ) (hL : L.Nonempty) :
    pot L C 0 = (log (C.card : ℝ) - log (L.card : ℝ)) / log 2 := by
  have hn : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr hL
  unfold pot
  rw [score_zero,score_zero,← mul_sub,mul_div_mul_left _ _ hn.ne']

theorem pot_self (L : Finset ℤ) (a : ℕ) : pot L L a = 0 := by simp [pot]

theorem total (hL : L.Nonempty) (m : ℕ) :
    (m : ℝ) - log (L.card : ℝ) / log 2 ≤ ∑ i ∈ Ico 0 m, digit L i := by
  have hn : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr hL
  have hs : 0 ≤ score L L m := by
    apply sum_nonneg
    intro z hz
    apply log_nonneg
    exact_mod_cast card_pos.mpr (show (fib L m (rem m z)).Nonempty from
      ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩)
  rw [digit_sum L (Nat.zero_le m), Nat.sub_zero, score_zero, sub_div,
    mul_div_mul_left _ _ hn.ne']
  linarith [div_nonneg hs (mass_pos hL).le]

#print axioms total
#print axioms total_diff
#print axioms pot_zero


theorem cover (h : L.image (rem b) ⊆ C.image (rem b)) (hab : a ≤ b) :
    L.image (rem a) ⊆ C.image (rem a) := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,he⟩ := mem_image.mp (h (mem_image_of_mem _ hx))
  exact mem_image.mpr ⟨y,hy,by rw [← rem_rem hab y,he,rem_rem hab]⟩

theorem child_cover (h : L.image (rem b) ⊆ C.image (rem b)) (hab : a ≤ b) (u : ℤ) :
    (fib L a u).image (rem b) ⊆ (fib C a u).image (rem b) := by
  intro v hv
  obtain ⟨y,hy,he⟩ := mem_image.mp (h (image_mono _ fib_sub hv))
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by rw [← rem_rem hab y,he,lower hab hv]⟩,he⟩

theorem child_size (L : Finset ℤ) (u : ℤ) (hab : a ≤ b) :
    ((fib L a u).image (rem b)).card ≤ 2^(b-a) := by
  have hp : 0 < (2:ℤ)^a := by positivity
  have bound (v : ℤ) (hv : v ∈ (fib L a u).image (rem b)) :
      0 ≤ v / (2^a:ℤ) ∧ v / (2^a:ℤ) < (2:ℤ)^(b-a) := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    refine ⟨Int.ediv_nonneg (Int.emod_nonneg _ (by positivity)) hp.le,
      (Int.ediv_lt_iff_lt_mul hp).mpr ?_⟩
    rw [← pow_add, Nat.sub_add_cancel hab]
    exact Int.emod_lt_of_pos _ (by positivity)
  rw [← card_range (2^(b-a))]
  apply card_le_card_of_injOn (fun v : ℤ => (v / (2^a:ℤ)).toNat)
  · intro v hv
    apply mem_range.mpr
    have h := bound v hv
    exact_mod_cast (show ((v / (2^a:ℤ)).toNat : ℤ) < (2:ℤ)^(b-a) by
      rw [Int.toNat_of_nonneg h.1]
      exact h.2)
  · intro v hv w hw he
    have he' := congrArg Int.ofNat he
    change ((v / (2^a:ℤ)).toNat : ℤ) = ((w / (2^a:ℤ)).toNat : ℤ) at he'
    rw [Int.toNat_of_nonneg (bound v hv).1, Int.toNat_of_nonneg (bound w hw).1] at he'
    have A := Int.emod_add_mul_ediv v (2^a)
    have B := Int.emod_add_mul_ediv w (2^a)
    change rem a v + _ = _ at A
    change rem a w + _ = _ at B
    rw [lower hab hv,he'] at A
    rw [lower hab hw] at B
    exact A.symm.trans B

theorem gibbs {s : Finset ℤ} {p q : ℤ → ℝ} {P : ℝ}
    (hp : ∀ v ∈ s, 0 < p v) (hq : ∀ v ∈ s, 0 < q v)
    (hP : 0 < P) (hm : ∑ v ∈ s, p v = P) (hs : ∑ v ∈ s, q v ≤ 1) :
    (∑ v ∈ s, p v * log (q v)) ≤ ∑ v ∈ s, p v * (log (p v) - log P) := by
  rw [← sub_nonpos,← sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ s, (P * q v - p v) := by
      apply sum_le_sum
      intro v hv
      have hpv := hp v hv
      have hqv := hq v hv
      have h := Real.log_le_sub_one_of_pos
        (show 0 < P * q v / p v by positivity)
      rw [log_div (by positivity) hpv.ne', log_mul hP.ne' hqv.ne'] at h
      have hh := mul_le_mul_of_nonneg_left h hpv.le
      rw [mul_sub _ (P * q v / p v), mul_div_cancel₀ _ hpv.ne'] at hh
      linarith
    _ ≤ 0 := by
      rw [sum_sub_distrib, ← mul_sum, hm, sub_nonpos]
      exact (mul_le_mul_of_nonneg_left hs hP.le).trans (mul_one P).le

theorem pot_gap (hL : L.Nonempty) (hab : a ≤ b)
    (h : L.image (rem b) ⊆ C.image (rem b)) :
    pot L C b ≤ pot L C a := by
  have hh : ∑ u ∈ L.image (rem a), diff L C a b u ≤ ∑ u ∈ L.image (rem a), diff L L a b u := by
    apply sum_le_sum
    intro u hu
    have hP := fib_pos hu
    have hQ := fib_pos (cover h hab hu)
    let s := (fib L a u).image (rem b)
    have hq (v) (hv : v ∈ s) := fib_pos (h (image_mono _ fib_sub hv))
    have hs : (∑ v ∈ s, ((fib C b v).card : ℝ)) ≤ (fib C a u).card := by
      rw [← child_count C hab u]
      exact sum_le_sum_of_subset_of_nonneg (child_cover h hab u) (by intros; positivity)
    refine le_trans ?_ (gibbs (s:=s) (q:=fun v => (fib C b v).card / ((fib C a u).card:ℝ))
      (fun v hv => fib_pos (image_mono _ fib_sub hv)) (fun v hv => div_pos (hq v hv) hQ)
      hP (child_count L hab u) (by rw [← split_div]; exact (div_le_one hQ).mpr hs))
    exact sum_le_sum fun v hv => by rw [log_div (hq v hv).ne' hQ.ne']
  rw [total_diff L C hab, total_diff L L hab] at hh
  unfold pot
  exact div_le_div_of_nonneg_right (by linarith) (mass_pos hL).le

theorem digit_nonneg (hL : L.Nonempty) (i : ℕ) : 0 ≤ digit L i := by
  have hab := Nat.le_succ i
  have hh : ∑ u ∈ L.image (rem i), (fib L i u).card * (-log 2) ≤
      ∑ u ∈ L.image (rem i), diff L L i (i+1) u := by
    apply sum_le_sum
    intro u hu
    have hP := fib_pos hu
    let s := (fib L i u).image (rem (i+1))
    have hs : (∑ _v ∈ s, (1:ℝ)/2) ≤ 1 := by
      have hw : (s.card : ℝ) ≤ 2 := by
        exact_mod_cast (show s.card ≤ 2 by simpa [s] using child_size L u hab)
      rw [sum_const, nsmul_eq_mul]
      linarith
    refine le_trans ?_ (gibbs (s:=s) (q:=fun _ => (1:ℝ)/2)
      (fun v hv => fib_pos (image_mono _ fib_sub hv)) (by intros; norm_num)
      hP (child_count L hab u) hs)
    rw [← sum_mul, child_count L hab u, one_div, log_inv]
  rw [← sum_mul, split_count, total_diff L L hab] at hh
  unfold digit
  rw [sub_nonneg, div_le_one (mass_pos hL)]
  linarith

#print axioms pot_gap
#print axioms digit_nonneg
#print axioms child_size

variable {F : ℕ → ℝ} {γ β : ℝ}

def Move (L C E : Finset ℤ) (a b : ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ u ∈ L.image (rem a), ∀ S ⊆ (fib L a u).image (rem b), ∀ t : ℕ,
    (∀ v ∈ S, t < (fib C b v).card) →
    (2:ℝ)^(b-a) * F S.card ≤
      (((fib E a u).image (rem b)).filter fun w => t < (fib E b w).card).card

theorem move_of_neighbors
    (nbr : ℤ → ℤ → Finset ℤ)
    (expand : ∀ u ∈ L.image (rem a), ∀ S ⊆ (fib L a u).image (rem b),
      (2:ℝ)^(b-a) * F S.card ≤ (S.biUnion (nbr u)).card)
    (maps : ∀ u ∈ L.image (rem a), ∀ v ∈ (fib L a u).image (rem b),
      ∀ w ∈ nbr u v, w ∈ (fib E a u).image (rem b) ∧
        (fib C b v).card ≤ (fib E b w).card) :
    Move L C E a b F := by
  intro u hu S hs t ht
  refine (expand u hu S hs).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro w hw
  obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hw
  have hm := maps u hu v (hs hv) w hw
  exact mem_filter.mpr ⟨hm.1,(ht v hv).trans_le hm.2⟩

structure Curve (F : ℕ → ℝ) (n : ℕ) (γ β : ℝ) : Prop where
  slope : 0 ≤ γ
  unit : γ ≤ 1
  fee : 0 ≤ β
  zero : F 0 = 0
  pos : ∀ j : ℕ, j < 2^n → F j < F (j+1)
  dec : ∀ i j : ℕ, i ≤ j → j < 2^n → F (j+1) - F j ≤ F (i+1) - F i
  support : ∀ j : ℕ, 0 < j → j ≤ 2^n →
    (1-γ) * log ((j : ℝ) / 2^n) - log (F j) ≤
      β * log 2 * (F j * 2^n / j - 1)

theorem Move.out (h : Move L C E a b F) (hf : 0 < F 1)
    (hc : L.image (rem b) ⊆ C.image (rem b)) :
    L.image (rem a) ⊆ E.image (rem a) := by
  intro u hu
  obtain ⟨x,hx,he⟩ := mem_image.mp hu
  have hv := fib_pos (hc (mem_image_of_mem _ hx))
  have hw : rem b x ∈ (fib L a u).image (rem b) :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hx,he⟩)
  have he' := h u hu {rem b x} (singleton_subset_iff.mpr hw) 0
    (fun v hv' => by rw [mem_singleton.mp hv']; exact_mod_cast hv)
  rw [card_singleton] at he'
  have hp := (mul_pos (pow_pos (show (0:ℝ)<2 by norm_num) _) hf).trans_le he'
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨y,hy,_⟩ := mem_image.mp (mem_filter.mp hw).1
  exact mem_image.mpr ⟨y,mem_filter.mp hy⟩

theorem level_count (s : Finset ℤ) (f : ℤ → ℕ) (m : ℕ) (h : ∀ i ∈ s, f i ≤ m) :
    (∑ t ∈ range m, ((s.filter fun i => t < f i).card : ℝ)) = ∑ i ∈ s, (f i : ℝ) := by
  calc
    _ = ∑ t ∈ range m, ∑ i ∈ s, if t < f i then (1:ℝ) else 0 := by
      exact sum_congr rfl fun t _ => by rw [← sum_filter]; simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      have hh : (range m).filter (fun t => t < f i) = range (f i) := by
        ext t
        simp only [mem_filter, mem_range]
        exact and_iff_right_of_imp (fun ht => ht.trans_le (h i hi))
      rw [← sum_filter,hh]
      simp

theorem Move.level (h : Move L C E a b F) (hab : a ≤ b)
    (hu : u ∈ L.image (rem a)) (m : ℕ) :
    (2:ℝ)^(b-a) * (∑ t ∈ range m, F (((fib L a u).image (rem b)).filter
      fun v => t < (fib C b v).card).card) ≤ (fib E a u).card := by
  let S := (fib E a u).image (rem b)
  let f v := (fib E b v).card
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ range m, ((S.filter fun i => t < f i).card : ℝ) := by
      apply sum_le_sum
      exact fun t _ => h u hu _ (filter_subset _ _) t (fun v hv => (mem_filter.mp hv).2)
    _ ≤ ∑ t ∈ range (m + E.card), ((S.filter fun i => t < f i).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right _ _)) (by intros; positivity)
    _ = _ := by
      rw [level_count S f _ (fun i _ => (card_le_card fib_sub).trans (Nat.le_add_left _ _))]
      exact child_count E hab u

#print axioms Move.level
#print axioms Move.out
#print axioms move_of_neighbors

end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
/-! The reachable-cardinality dual of the packet inequality. -/

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real

variable {L C E B : Finset ℤ} {a b : ℕ} {u v : ℤ}
variable {F : ℕ → ℝ} {γ β R : ℝ}

def Local (F : ℕ → ℝ) (n : ℕ) (γ β : ℝ) : Prop :=
  ∀ {s : Finset ℤ} {A D : ℕ} {p q : ℤ → ℕ} {P H : ℝ}, s.card ≤ 2^n →
    (∀ i ∈ s, 0 < p i ∧ p i ≤ A) →
    (∀ i ∈ s, 0 < q i ∧ q i ≤ D) →
    0 < P → 0 < H → (∑ i ∈ s, (p i : ℝ)) = P →
    (2:ℝ)^n * (∑ t ∈ range D, F (s.filter fun i => t < q i).card) ≤ H →
    γ * ((n : ℝ) * log 2 + ∑ i ∈ s, ((p i : ℝ)/P) * log ((p i : ℝ)/P)) ≤
      (∑ i ∈ s, ((p i : ℝ)/P) * (log ((p i : ℝ)/P) - log ((q i : ℝ)/H))) +
        β * log 2 * (2^n * (∑ t ∈ range A, F (s.filter fun i => t < p i).card) / P - 1)

theorem unnorm {s : Finset ℤ} {p q : ℤ → ℝ} {P H : ℝ}
    (hq : ∀ i ∈ s, 0 < q i) (hH : 0 < H) :
    (∑ i ∈ s, (p i / P) * log (q i / H)) =
      (∑ i ∈ s, p i * (log (q i) - log H)) / P := by
  rw [split_div]
  exact sum_congr rfl fun i hi => by rw [log_div (hq i hi).ne' hH.ne', div_mul_eq_mul_div]

theorem center_sum {s : Finset ℤ} {p q : ℤ → ℝ} {P H U V n : ℝ}
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hP : 0 < P) (hH : 0 < H) (hβ : 0 ≤ β) (hV : U ≤ V)
    (h : γ * (n * log 2 + ∑ i ∈ s, (p i / P) * log (p i / P)) ≤
      (∑ i ∈ s, (p i / P) * (log (p i / P) - log (q i / H))) +
        β * log 2 * (U / P - 1)) :
    γ * (P * (n * log 2) + ∑ i ∈ s, p i * (log (p i) - log P)) ≤
      (∑ i ∈ s, p i * (log (p i) - log P)) -
      (∑ i ∈ s, p i * (log (q i) - log H)) + β * log 2 * (V - P) := by
  have aux (i : ℤ) : (p i / P) * (log (p i / P) - log (q i / H)) =
      (p i / P) * log (p i / P) - (p i / P) * log (q i / H) := mul_sub _ _ _
  simp only [aux, sum_sub_distrib] at h
  rw [unnorm hp hP, unnorm hq hH] at h
  have h' := mul_le_mul_of_nonneg_right h hP.le
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ hP.ne', add_mul, sub_mul,
    div_mul_cancel₀ _ hP.ne', div_mul_cancel₀ _ hP.ne', mul_assoc (β * log 2),
    sub_mul, div_mul_cancel₀ _ hP.ne'] at h'
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h'' := mul_le_mul_of_nonneg_left hV (mul_nonneg hβ h₂.le)
  linarith only [h',h'']

def crossDiff (L C E : Finset ℤ) (a b : ℕ) (u : ℤ) : ℝ :=
  ∑ v ∈ (fib L a u).image (rem b), (fib L b v).card *
    (log ((fib C b v).card : ℝ) - log ((fib E a u).card : ℝ))

theorem total_cross (L C E : Finset ℤ) (hab : a ≤ b) :
    ∑ u ∈ L.image (rem a), crossDiff L C E a b u = score L C b - score L E a := by
  unfold score
  rw [← sum_sub_distrib, ← split L a]
  apply sum_congr rfl
  intro u hu
  unfold crossDiff
  let f v := log ((fib C b v).card : ℝ) - log ((fib E a u).card : ℝ)
  refine Eq.trans ?_ ((split_const (fib L a u) b f).trans ?_)
  · exact sum_congr rfl fun v hv => by rw [fib_fib hab (lower hab hv)]
  · exact sum_congr rfl fun z hz => by simp only [f,(mem_filter.mp hz).2]

theorem local_step (hab : a ≤ b) (hc : L.image (rem b) ⊆ C.image (rem b))
    (cv : Curve F (b-a) γ β) (cen : Local F (b-a) γ β)
    (many : Move L C E a b F) (single : Move L L B a b F)
    (hu : u ∈ L.image (rem a)) :
    γ * ((fib L a u).card * (((b-a:ℕ):ℝ) * log 2) + diff L L a b u) ≤
      diff L L a b u - crossDiff L C E a b u +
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
    (cv : Curve F (b-a) γ β) (cen : Local F (b-a) γ β)
    (many : Move L C E a b F) (single : Move L L B a b F)
    (bound : (B.card : ℝ) ≤ R * L.card) :
    γ * (∑ i ∈ Ico a b, digit L i) ≤ pot L E a - pot L C b + β * (R - 1) := by
  have h := sum_le_sum (s:=L.image (rem a)) fun u hu =>
    local_step hab hc cv cen many single hu
  have h0 : 0 < F 1 := by simpa [cv.zero] using cv.pos 0 (by positivity)
  have hs : (∑ u ∈ L.image (rem a), ((fib B a u).card : ℝ)) ≤ (B.card : ℝ) := by
    rw [← split_count B a]
    exact sum_le_sum_of_subset_of_nonneg (single.out h0 (Subset.refl _)) (by intros; positivity)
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

section Trip

def pad (δ : ℝ) (i : ℕ) := if i = 0 then δ else 0
def raised (L : Finset ℤ) (δ : ℝ) (i : ℕ) := digit L i + pad δ i

inductive Trip {α : Type} (L : Finset ℤ) (m : ℕ) (a b : α → ℕ)
    (γ fee : α → ℝ) : List α → ℕ → Finset ℤ → Prop
  | nil : Trip L m a b γ fee [] m L
  | cons {j : α} {ps : List α} {t : ℕ} {C E B : Finset ℤ} {β R : ℝ} {F : ℕ → ℝ}
      (before : Trip L m a b γ fee ps t C) (order : a j ≤ b j) (gap : b j ≤ t)
      (cv : Curve F (b j - a j) (γ j) β)
      (many : Move L C E (a j) (b j) F) (single : Move L L B (a j) (b j) F)
      (count : (B.card : ℝ) ≤ R * L.card) (price : β * (R - 1) ≤ fee j) :
      Trip L m a b γ fee (j :: ps) (a j) E

variable {δ : ℝ} {m t : ℕ} {α : Type}
  {lo hi : α → ℕ} {rate fee : α → ℝ} {ps : List α}

theorem pad_mono (hδ : 0 ≤ δ) (hab : a ≤ b) : pad δ b ≤ pad δ a := by
  unfold pad
  split_ifs <;> first | exact le_rfl | exact hδ | omega

theorem raised_sum (L : Finset ℤ) (δ : ℝ) (hab : a ≤ b) :
    (∑ i ∈ Ico a b, raised L δ i) =
      (∑ i ∈ Ico a b, digit L i) + (pad δ a - pad δ b) := by
  have h := sum_Ico_sub (pad δ) hab
  rw [sum_sub_distrib] at h
  have h0 : (∑ i ∈ Ico a b, pad δ (i+1)) = 0 := by simp [pad]
  rw [h0] at h
  simp only [raised, sum_add_distrib]
  linarith

theorem raised_nonneg (hL : L.Nonempty) (hδ : 0 ≤ δ) (i : ℕ) : 0 ≤ raised L δ i := by
  apply add_nonneg (digit_nonneg hL i)
  unfold pad
  split <;> simp [hδ]

theorem raised_total (hL : L.Nonempty) (hm : 0 < m) (δ : ℝ) :
    (m : ℝ) - log (L.card : ℝ) / log 2 + δ ≤ ∑ i ∈ Ico 0 m, raised L δ i := by
  rw [raised_sum L δ (Nat.zero_le m)]
  simpa [pad,hm.ne'] using add_le_add_left (total hL m) δ

theorem Trip.bound (cen : ∀ {F : ℕ → ℝ} {n : ℕ} {γ β : ℝ},
      Curve F n γ β → Local F n γ β)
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
  | @cons j ps t C E B β R F before order gap cv many single count price ih =>
    have hc := cover ih.1 gap
    have h0 : 0 < F 1 := by simpa [cv.zero] using cv.pos 0 (by positivity)
    refine ⟨many.out h0 hc,?_⟩
    have h := step_of_local hL order hc cv (cen cv) many single count
    have hg := pot_gap hL gap ih.1
    have hr := mul_le_mul_of_nonneg_right cv.unit (sub_nonneg.mpr (pad_mono hδ order))
    simp only [List.map_cons, List.sum_cons]
    rw [raised_sum L δ order,mul_add]
    linarith only [h,hg,hr,price,ih.2,pad_mono hδ gap]

theorem passage_of_local (cen : ∀ {F : ℕ → ℝ} {n : ℕ} {γ β : ℝ},
      Curve F n γ β → Local F n γ β)
    (hL : L.Nonempty) (hδ : 0 ≤ δ) (r : Trip L m lo hi rate fee ps t E) :
    (ps.map (fun j => rate j * ∑ i ∈ Ico (lo j) (hi j), raised L δ i)).sum ≤
      (log (E.card : ℝ) - log (L.card : ℝ)) / log 2 + δ + (ps.map fee).sum := by
  have h := Trip.bound cen hL hδ r
  have hp := pot_gap hL (Nat.zero_le t) h.1
  rw [pot_zero L E hL] at hp
  have hd := pad_mono hδ (Nat.zero_le t)
  rw [show pad δ 0 = δ from rfl] at hd
  linarith only [h.2,hp,hd]

#print axioms raised_total
#print axioms raised_nonneg
#print axioms passage_of_local

end Trip


end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
/-! Ordinary windows. Layering the multiplicities only increases the deficit. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real

variable {L C : Finset ℤ} {a b m : ℕ} {u : ℤ}
    {W : ℕ → ℝ} {α β κ δ R : ℝ}

/-- The number of inputs with the same low b bits is controlled by the unused high bits. -/
theorem fib_limit (hb : b ≤ m) (hl : ∀ z ∈ L, rem m z = z) (u : ℤ) :
    (fib L b u).card ≤ 2^(m-b) := by
  have h : (fib L b u).image (rem m) = fib L b u := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      rw [hl _ (fib_sub hy)]
      exact hy
    · intro hz
      exact mem_image.mpr ⟨z,hz,hl _ (fib_sub hz)⟩
  simpa only [h] using child_size L u hb

theorem layer_identity {s : Finset ℤ} {p : ℤ → ℕ} {M : ℕ} (hp : ∀ i ∈ s, p i ≤ M)
    (f : ℤ → ℝ) :
    (∑ t ∈ range M, ∑ i ∈ s with t < p i, f i) = ∑ i ∈ s, (p i : ℝ) * f i := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hh : (range M).filter (fun t => t < p i) = range (p i) := by
    ext t
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun ht => ht.trans_le (hp i hi))
  rw [← sum_filter,hh]
  simp

theorem uniform_compare {s : Finset ℤ} {p : ℤ → ℕ} {P : ℝ}
    (hp : ∀ i ∈ s, 0 < (p i : ℝ)) (hP : 0 < P)
    (hm : ∑ i ∈ s, (p i : ℝ) = P) {T : Finset ℤ} (ht : T ⊆ s) :
    (∑ i ∈ T, (log (p i : ℝ) - log P)) ≤ -(T.card : ℝ) * log (T.card : ℝ) := by
  by_cases he : T = ∅
  · simp [he]
  have hs : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hq : (∑ i ∈ T, (p i : ℝ) / P) ≤ 1 := by
    rw [← split_div, div_le_one hP, ← hm]
    exact sum_le_sum_of_subset_of_nonneg ht (by intros; positivity)
  have h := gibbs (s:=T) (p:=fun _ => 1) (q:=fun i => (p i : ℝ) / P)
    (fun _ _ => zero_lt_one) (fun i hi => div_pos (hp i (ht hi)) hP)
    hs (by simp) hq
  refine le_trans ?_ (h.trans ?_)
  · exact sum_le_sum fun i hi => by rw [one_mul, log_div (hp _ (ht hi)).ne' hP.ne']
  · simp

theorem layer_affine {s : Finset ℤ} {p : ℤ → ℕ} {M N : ℕ} {P d : ℝ}
    (hp : ∀ i ∈ s, 0 < (p i : ℝ)) (hp' : ∀ i ∈ s, p i ≤ M)
    (hn : s.card ≤ N) (hP : 0 < P) (hm : ∑ i ∈ s, (p i : ℝ) = P)
    (hlin : ∀ j : ℕ, j ≤ N →
      j * (d - log (j : ℝ)) ≤ α * j + β * W j + κ) :
    P * d + ∑ i ∈ s, (p i : ℝ) * (log (p i : ℝ) - log P) ≤
      α * P + β * (∑ t ∈ range M, W (s.filter fun i => t < p i).card) + M * κ := by
  let T (t : ℕ) := s.filter fun i => t < p i
  have h (t : ℕ) :
      (T t).card * d + (∑ i ∈ T t, (log (p i : ℝ) - log P)) ≤
        α * (T t).card + β * W (T t).card + κ := by
    have hs : T t ⊆ s := filter_subset _ _
    have hv := uniform_compare hp hP hm hs
    linarith only [hv,hlin _ ((card_le_card hs).trans hn)]
  have H := sum_le_sum (s:=range M) fun t _ => h t
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_range, nsmul_eq_mul, T,
    level_count s p M hp', layer_identity hp',hm] at H
  exact H

def cost (L : Finset ℤ) (a b m : ℕ) (W : ℕ → ℝ) (u : ℤ) :=
  ∑ t ∈ range (2^(m-b)), W (((fib L a u).image (rem b)).filter
    fun v => t < (fib L b v).card).card

theorem ordinary (hL : L.Nonempty) (hδ : 0 ≤ δ) (hab : a ≤ b) (hb : b ≤ m)
    (hl : ∀ z ∈ L, rem m z = z) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (bound : (∑ u ∈ L.image (rem a), cost L a b m W u) ≤ R * L.card)
    (hlin : ∀ j : ℕ, j ≤ 2^(b-a) →
      j * (((((b-a:ℕ):ℝ) + δ) * log 2) - log (j : ℝ)) ≤ α * j + β * W j + κ) :
    (∑ i ∈ Ico a b, raised L δ i) ≤
      (α * L.card + β * (R * L.card) + 2^a * (2^(m-b) * κ)) / (L.card * log 2) := by
  have hs (u : ℤ) (hu : u ∈ L.image (rem a)) :
      (fib L a u).card * ((((b-a:ℕ):ℝ) + δ) * log 2) + diff L L a b u ≤
        α * (fib L a u).card + β * cost L a b m W u + (2:ℝ)^(m-b) * κ := by
    have h := layer_affine (s:=(fib L a u).image (rem b)) (p:=fun i => (fib L b i).card)
      (fun i hi => fib_pos (image_mono _ fib_sub hi)) (fun i _ => fib_limit hb hl i)
      (child_size L u hab) (fib_pos hu) (child_count L hab u) hlin
    simp only [Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  have h := sum_le_sum (s:=L.image (rem a)) hs
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, split_count, total_diff L L hab,sum_const,nsmul_eq_mul] at h
  have hm : ((L.image (rem a)).card : ℝ) ≤ 2^a := by
    have hw := child_size L 0 (Nat.zero_le a)
    simpa [fib,rem] using (Nat.cast_le (α:=ℝ)).mpr hw
  have hκ : (∑ _u ∈ L.image (rem a), (2:ℝ)^(m-b) * κ) ≤ 2^a * (2^(m-b) * κ) := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  rw [sum_const,nsmul_eq_mul] at hκ
  have hpa : pad δ a ≤ δ := by unfold pad; split <;> simp [hδ]
  have hpb : 0 ≤ pad δ b := by unfold pad; split <;> simp [hδ]
  have hp := mul_le_mul_of_nonneg_right (show pad δ a - pad δ b ≤ δ by linarith) (mass_pos hL).le
  rw [raised_sum L δ hab, digit_sum L hab, le_div_iff₀ (mass_pos hL), add_mul, add_mul,
    div_mul_cancel₀ _ (mass_pos hL).ne']
  linarith only [h,mul_le_mul_of_nonneg_left bound hβ,hκ,hp]

theorem single_cost (hab : a ≤ b) (m : ℕ) {F : ℕ → ℝ}
    (h : Move L L C a b F) (hf : 0 < F 1) :
    (∑ u ∈ L.image (rem a), cost L a b m (fun j => (2:ℝ)^(b-a) * F j) u) ≤ C.card := by
  rw [← split_count C a]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (h.out hf (Subset.refl _))
    (fun i _ _ => Nat.cast_nonneg _))
  exact sum_le_sum fun u hu => by unfold cost; rw [← mul_sum]; exact h.level hab hu _

#print axioms ordinary
#print axioms single_cost

end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
