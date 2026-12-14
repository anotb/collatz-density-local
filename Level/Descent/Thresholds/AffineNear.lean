module

public import Level.Descent.Thresholds.AffineAllowance
public import Level.Descent.Thresholds.Final

/-!
# Charging the earlier states close to a record

Each earlier state determines the date and value of its final minimum.
Every state within 80 score units of that minimum passes the ballot
test with allowance 80 for its whole future.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record.Affine

open Finset CollatzLocal.Rival CollatzLocal.Slide

/-- A finite ambient set containing every earlier state of a pinned arrival. -/
theorem finite_pool (N M : ℕ) :
    ∃ S : Finset ℕ, ∀ x < N, ∀ i < M, advance x i ∈ S := by
  refine ⟨(range N).biUnion fun x => (range M).image (advance x), ?_⟩
  intro x hx i hi
  exact mem_biUnion.mpr ⟨x,mem_range.mpr hx,mem_image_of_mem _ (mem_range.mpr hi)⟩

noncomputable def pool : Finset ℕ := (finite_pool (2 ^ 238000) 50000001).choose

def Close (y j : ℕ) : Prop := 27 * j < 43 * oddCount y j + 80

instance (y j : ℕ) : Decidable (Close y j) := by unfold Close; infer_instance

def Past (z y : ℕ) : Prop :=
  z ≤ y ∧ y % 3 ≠ 0 ∧ ∃ j, Low 27 43 y j ∧ advance y j = z ∧ Close y j

open Classical in
noncomputable def near (z : ℕ) : Finset ℕ := pool.filter (Past z)

variable {z w x y t i j : ℕ}

theorem past (h : y ∈ near z) : Past z y := by
  classical
  exact (mem_filter.mp h).2

private theorem unique (hi : Low 27 43 y i) (ei : advance y i = z) (si : Steep 27 43 z)
    (hj : Low 27 43 y j) (ej : advance y j = w) (sj : Steep 27 43 w) : i = j := by
  rw [← ei] at si
  rw [← ej] at sj
  exact Nat.le_antisymm (order hi sj) (order hj si)

private theorem same (hz : y ∈ near z) (hs : Steep 27 43 z) (hw : y ∈ near w)
    (ht : Steep 27 43 w) : z = w := by
  obtain ⟨_,_,i,hi,ei,_⟩ := past hz
  obtain ⟨_,_,j,hj,ej,_⟩ := past hw
  rw [unique hi ei hs hj ej ht] at ei
  exact ei.symm.trans ej

private theorem future (hy : y ∈ near z) (hs : Steep 27 43 z) (n : ℕ) : Clear 80 n y := by
  obtain ⟨_,_,j,hj,ej,hc⟩ := past hy
  unfold Close at hc
  intro i hi _
  rcases le_or_gt i j with hl|hl
  · have := hj i hl
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hl.le
  have h := hs u u (by omega) le_rfl
  rw [hu, joint, ej]
  omega

theorem near_price {S : Finset ℕ} {n : ℕ}
    (h : ∀ z ∈ S, 2 ^ (n + 4) ≤ z ∧ z % 3 ≠ 0 ∧ Steep 27 43 z) :
    ∑ z ∈ S, harm (near z) ≤ 19.5 * (0.494 * price 27 43 n) := by
  classical
  have hd : Set.PairwiseDisjoint (S : Set ℕ) near := by
    intro z hz w hw hn
    exact disjoint_left.mpr fun _ hy hy' => hn (same hy (h _ hz).2.2 hy' (h _ hw).2.2)
  have hu : harm (S.biUnion near) = ∑ z ∈ S, harm (near z) := sum_biUnion hd
  rw [← hu]
  apply price_all
  intro y hy
  obtain ⟨z,hz,hm⟩ := mem_biUnion.mp hy
  exact ⟨(h _ hz).1.trans (past hm).1,(past hm).2.1,future hm (h _ hz).2.2⟩

private theorem decay (h : Low 27 43 y j) (hj : 0 < j) : gain y j ≤ 0.997 := by
  have ht : 43 * oddCount y j ≤ 27 * j := by simpa [advance] using h.left (Nat.zero_le _)
  apply le_of_pow_le_pow_left₀ (n := 43) (by decide) (by norm_num)
  rw [gain, div_pow, ← pow_mul, ← pow_mul, mul_comm (oddCount y j), mul_comm j]
  calc
    _ ≤ ((3 : ℝ)^27 / 2^43) ^ j := by
      rw [div_pow, ← pow_mul, ← pow_mul]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) (by positivity)
    _ ≤ ((3 : ℝ)^27 / 2^43) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    _ ≤ _ := by norm_num

theorem higher (hz : 2 ^ 16 ≤ z) (h : Low 27 43 y j) (he : advance y j = z) :
    z ≤ y := by
  rcases j.eq_zero_or_pos with rfl|hj
  · exact he.ge
  have hu := h.offset (by decide) (by decide)
  rw [he] at hu
  have hl : (65536 : ℝ) ≤ z := by exact_mod_cast hz
  have hv := mul_le_mul_of_nonneg_right (decay h hj) (Nat.cast_nonneg (α := ℝ) y)
  have : (z : ℝ) ≤ y := by linarith only [hl,hu,hv]
  exact_mod_cast this

def back (x t j : ℕ) := advance x (t-j)

theorem finish (h : Low 27 43 x t) (he : advance x t = z) (hj : j ≤ t) :
    Low 27 43 (back x t j) j ∧ advance (back x t j) j = z := by
  have hh := h.suffix (Nat.sub_le t j)
  rw [Nat.sub_sub_self hj] at hh
  exact ⟨hh, by rw [back, ← Slide.add, Nat.sub_add_cancel hj, he]⟩

theorem member (hz : 2 ^ 16 ≤ z) (hp : Pinned z t x)
    (h : Low 27 43 x t) (he : advance x t = z) (hj : j < t)
    (hc : Close (back x t j) j) : back x t j ∈ near z := by
  classical
  have hb : 2 ^ 0 + 47 ≤ advance x t := by rw [he]; omega
  have ht := h.elapsed (by decide) (by decide) (Nat.zero_le _)
    (H := 238000) hp.2.2.1 hb
  obtain ⟨hl,hr⟩ := finish h he hj.le
  have hm : back x t j ∈ pool :=
    (finite_pool (2 ^ 238000) 50000001).choose_spec x hp.2.2.1 _ (by omega : t-j < 50000001)
  exact mem_filter.mpr ⟨hm,higher hz hl hr,unit_cut hp.1 (by omega : 0 < t - j),j,hl,hr,hc⟩

theorem injective (hs : Steep 27 43 z) (h : Low 27 43 x t) (he : advance x t = z)
    (hi : i < t) (hj : j < t) (eq : back x t i = back x t j) : i = j := by
  obtain ⟨li,ei⟩ := finish h he hi.le
  obtain ⟨lj,ej⟩ := finish h he hj.le
  rw [eq] at li ei
  exact unique li ei hs lj ej hs

end CollatzLocal.Descent.Record.Affine
end
