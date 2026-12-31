module
public import D37DecodePrefix

/-! Keep only the first two possible rotations at the retained pair. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Decode
open Finset

def Two (m : ℕ) (B : Finset ℕ) (x : ℕ) : Prop :=
  x ∈ B ∧ (2*x)%3^m ∈ B

def Both (m : ℕ) (B : Finset ℕ) (l : Label) : Prop :=
  Two m B l.x ∧ Two m B l.y

def PairBound (P : Prices) (m : ℕ) (B : Finset ℕ) : Prop :=
  ∀ A : Finset Label, (∀ l ∈ A, l.ok m (range (3^m)) ∧ Both m B l) →
    9/(88*(3:ℚ)^m) * (∑ l ∈ A, l.pay P m) ≤
      525333/1000000 * (max (3*(B.card:ℚ)/(2*3^m)) (2^24/3^m))^2

variable {m n L R J : ℕ} {T : Starts} {P : Prices} {α : Rotations} {B : Finset ℕ}
set_option maxHeartbeats 2000000

theorem Prices.short_account {P : Prices} (hp : P.Checked) (ep : PairBound P m B)
    {α : Rotations} (ha : Offered α R)
    (hm : 10 ≤ m) (hmn : m ≤ n) (hL : L ≤ 3600) (hj : J ≤ 215000)
    (S : Finset History) (g : ∀ v ∈ S, v.Good T m n L R J (range (3^m)) ∧ Both m B (v.label m)) (hs : Roots n S)
    (B' : Finset ℕ) (v : ℕ → ℚ)
    (hv : ∑ r ∈ B', v r ≤ ∑ t ∈ S, t.pay P α) :
    (1-(J:ℚ)/49999999) * (3 * (∑ r ∈ B', v r) / (2*3^n)) ≤
      525333/1000000 * (max (3*(B.card:ℚ)/(2*3^m)) (2^24/3^m))^2 := by
  let A := S.image fun t => t.label m
  have hi : ∀ t ∈ S, t.label m ∈ A := fun _ ht => Finset.mem_image_of_mem _ ht
  have he : ∀ l ∈ A, l.ok m (range (3^m)) ∧ Both m B l := by
    intro l hl
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨(g t ht).1.endpoint,(g t ht).2⟩
  have hJ : (J:ℚ) ≤ 215000 := by exact_mod_cast hj
  have hn : 0 ≤ 1-(J:ℚ)/49999999 := by linarith only [hJ]
  have h : (1-(J:ℚ)/49999999) * (∑ r ∈ B', v r) ≤
      3/44 * (3:ℚ)^(n-m) * (∑ l ∈ A, l.pay P m) := by
    refine le_trans (mul_le_mul_of_nonneg_left hv hn) ?_
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hi, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    exact label_sum hp ha hm hL _
      (fun _ ht => (g _ (Finset.mem_filter.mp ht).1).1)
      (hs.subset (Finset.filter_subset _ _)) (he l hl).1
      (fun _ ht => (Finset.mem_filter.mp ht).2)
  calc
    _ = 3 * ((1-(J:ℚ)/49999999) * (∑ r ∈ B', v r)) / (2*3^n) := by ring
    _ ≤ 3 * (3/44 * (3:ℚ)^(n-m) * (∑ l ∈ A, l.pay P m)) / (2*3^n) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
    _ = 9/(88*(3:ℚ)^m) * (∑ l ∈ A, l.pay P m) := by
      rw [show (3:ℚ)^n = 3^(n-m) * 3^m by rw [← pow_add, Nat.sub_add_cancel hmn]]
      field_simp
      ring
    _ ≤ _ := ep A he

theorem Prices.full_short (hp : P.Checked) (ep : PairBound P m B)
    (ha : Offered α R) (hm : 10 ≤ m) (hmn : m ≤ n) (hL : 3100 ≤ L) (hu : L ≤ 3600)
    (hj : J ≤ 215000) (hJ : 16*3^n ≤ (2:ℕ)^J)
    (S : Finset History) (g : ∀ t ∈ S, t.Retained T m n L R J (range (3^m)) ∧ Both m B ((t.stop m).label m)) (hs : Roots n S)
    (B' : Finset ℕ) (v : ℕ → ℚ)
    (hv : ∑ r ∈ B', v r ≤ ∑ t ∈ S, t.fullPay m P α) :
    (1-(J:ℚ)/49999999) * (3 * (∑ r ∈ B', v r) / (2*3^n)) ≤
      525333/1000000 * (max (3*(B.card:ℚ)/(2*3^m)) (2^24/3^m))^2 := by
  have h := History.stop_sum hp ha S (J:=J) (fun t ht => (g t ht).1.horizon)
      (fun t ht => (g t ht).1.valid) m
  refine Prices.short_account hp ep ha hm hmn hu hj _ (T:=T) ?_ ?_ B' v (hv.trans h)
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(g t ht).1.good hm hL hJ,(g t ht).2⟩
  · intro x hx y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hy
    exact hs t ht u hu'

#print axioms Prices.full_short
end CollatzLocal.Narrow.DensityRoute.Port.Decode
end
