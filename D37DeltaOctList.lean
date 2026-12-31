module
public import D37DeltaOctType
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
Three paths in the directed graph on eight labels. A path from a maximum
to a minimum saves at least 2a−1 in the sum of absolute values of its
interior labels. The three paths used below have disjoint interiors.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
open Finset
set_option maxHeartbeats 1800000

private theorem oneInside {a x : ℝ} (hx : a - x ≤ 1) (hy : x + a ≤ 1) :
    |x| ≤ 1-a :=
  abs_le.mpr ⟨by linarith only [hx], by linarith only [hy]⟩

private theorem twoInside {a x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a)
    (hi : a - x ≤ 1) (lo : y + a ≤ 1) (edge : x - y ≤ 1) :
    |x| + |y| ≤ 1 := by
  rcases le_total x 0 with hn|hp
  · rw [abs_of_nonpos hn]
    linarith only [hi,hy]
  rcases le_total 0 y with hy'|hy'
  · rw [abs_of_nonneg hy']
    linarith only [hx,lo]
  rw [abs_of_nonneg hp,abs_of_nonpos hy']
  linarith only [edge]

private theorem threeInside {a x y z : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a) (hz : |z| ≤ a)
    (hi : a - x ≤ 1) (lo : z + a ≤ 1) (e : x-y ≤ 1) (f : y-z ≤ 1) :
    |x| + |y| + |z| ≤ 1+a := by
  rcases le_total y 0 with hn|hp
  · rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h]
      linarith only [hi,hy,hz]
    rw [abs_of_nonneg h,abs_of_nonpos hn]
    linarith only [e,hz]
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    linarith only [lo,hx,hy]
  rw [abs_of_nonneg hp,abs_of_nonpos h]
  linarith only [f,hx]

private theorem unitEdge {t : ℕ → ℝ}
    (hd : ∀ i < 8, ∀ j < 8, t i - t j ≤ (small (delta i j) : ℝ))
    (i j : ℕ) (h : i < 8 ∧ j < 8 ∧ small (delta i j) ≤ 1) :
    t i - t j ≤ 1 :=
  (hd i h.1 j h.2.1).trans (by exact_mod_cast h.2.2)

private theorem centered {a : ℝ} (ha1 : a ≤ 1) (t : ℕ → ℝ)
    (ht : ∀ i < 8, |t i| ≤ a) (hm : t 0 = a)
    (j : ℕ) (hj : j < 8) (hm' : t j = -a)
    (hd : ∀ i < 8, ∀ j < 8, t i - t j ≤ (small (delta i j) : ℝ)) :
    (∑ i ∈ range 8, |t i|) ≤ 5 := by
  have hi (i : ℕ) (h : i < 8 ∧ small (delta 0 i) ≤ 1) : a - t i ≤ 1 := by
    rw [← hm]
    exact unitEdge hd 0 i ⟨by decide,h⟩
  have lo (i : ℕ) (h : i < 8 ∧ small (delta i j) ≤ 1) : t i + a ≤ 1 := by
    have v := unitEdge hd i j ⟨h.1,hj,h.2⟩
    rw [hm',sub_neg_eq_add] at v
    exact v
  have h₀ := ht 0 (by decide)
  have h₁ := ht 1 (by decide)
  have h₂ := ht 2 (by decide)
  have h₃ := ht 3 (by decide)
  have h₄ := ht 4 (by decide)
  have h₅ := ht 5 (by decide)
  have h₆ := ht 6 (by decide)
  have h₇ := ht 7 (by decide)
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one]
  by_cases half : 2*a ≤ 1
  · linarith only [half,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  have far : ¬ small (delta 0 j) ≤ 1 := by
    intro he
    linarith only [half,hm',hi j ⟨hj,he⟩]
  have a₁ := hi 1 (by decide)
  have a₂ := hi 2 (by decide)
  have a₄ := hi 4 (by decide)
  interval_cases j
  · exact (far (by decide)).elim
  · exact (far (by decide)).elim
  · exact (far (by decide)).elim
  · have b₁ := oneInside a₁ (lo 1 (by decide))
    have b₂ := oneInside a₂ (lo 2 (by decide))
    have b₄ := threeInside h₄ h₅ h₇ a₄ (lo 7 (by decide))
      (unitEdge hd 4 5 (by decide)) (unitEdge hd 5 7 (by decide))
    linarith only [ha1,b₁,b₂,b₄,h₀,h₃,h₆]
  · exact (far (by decide)).elim
  · have b₁ := oneInside a₁ (lo 1 (by decide))
    have b₄ := oneInside a₄ (lo 4 (by decide))
    have b₂ := twoInside h₂ h₃ a₂ (lo 3 (by decide)) (unitEdge hd 2 3 (by decide))
    linarith only [ha1,b₁,b₄,b₂,h₀,h₅,h₆,h₇]
  · have b₂ := oneInside a₂ (lo 2 (by decide))
    have b₄ := oneInside a₄ (lo 4 (by decide))
    have b₁ := twoInside h₁ h₅ a₁ (lo 5 (by decide)) (unitEdge hd 1 5 (by decide))
    linarith only [ha1,b₂,b₄,b₁,h₀,h₃,h₆,h₇]
  · have b₁ := twoInside h₁ h₃ a₁ (lo 3 (by decide)) (unitEdge hd 1 3 (by decide))
    have b₂ := twoInside h₂ h₆ a₂ (lo 6 (by decide)) (unitEdge hd 2 6 (by decide))
    have b₄ := twoInside h₄ h₅ a₄ (lo 5 (by decide)) (unitEdge hd 4 5 (by decide))
    linarith only [ha1,b₁,b₂,b₄,h₀,h₇]

theorem shape {a : ℝ} (_ha : 0 ≤ a) (ha1 : a ≤ 1) (t : ℕ → ℝ)
    (ht : ∀ i < 8, |t i| ≤ a) (hmin : ∃ i < 8, t i = -a) (hmax : ∃ i < 8, t i = a)
    (hd : ∀ i < 8, ∀ j < 8, t i - t j ≤ (small (delta i j) : ℝ)) :
    (∑ i ∈ range 8, |t i|) ≤ 5 := by
  obtain ⟨k,hk,hm⟩ := hmax
  obtain ⟨l,hl,hn⟩ := hmin
  let r : ℕ → ℕ := fun i => (k+i)%8
  have rb (i : ℕ) : r i < 8 := Nat.mod_lt _ (by decide)
  have eq : (∑ i ∈ range 8, |t (r i)|) = ∑ i ∈ range 8, |t i| := by
    refine sum_bij (fun i _ => r i) (fun i _ => mem_range.mpr (rb i)) ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj hij
      rw [mem_range] at hi hj
      change (k+i)%8 = (k+j)%8 at hij
      omega
    · intro i hi
      rw [mem_range] at hi
      refine ⟨delta k i,mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 8)),?_⟩
      change (k+((i+8-k)%8))%8 = i
      omega
  rw [← eq]
  refine centered ha1 (fun i => t (r i)) (fun i _ => ht _ (rb i)) ?_
    (delta k l) (Nat.mod_lt _ (by decide : 0 < 8)) ?_ ?_
  · change t ((k+0)%8) = a
    rwa [Nat.add_zero,Nat.mod_eq_of_lt hk]
  · have he : r (delta k l) = l := by unfold r delta; omega
    exact (congrArg t he).trans hn
  · intro i hi j hj
    have he : delta i j = delta (r i) (r j) := by unfold delta r; omega
    rw [he]
    exact hd _ (rb i) _ (rb j)

private theorem neighbors : ∀ i < 8,
    4 ≤ ((range 8).filter (fun j => small (delta i j) ≤ 1)).card ∧
    4 ≤ ((range 8).filter (fun j => small (delta j i) ≤ 1)).card := by
  decide +kernel

theorem nearHigh {a : ℝ} (_ha : 0 ≤ a) (_ha1 : a ≤ 1) (t : ℕ → ℝ)
    (_ht : ∀ i < 8, |t i| ≤ a) (_hmin : ∃ i < 8, t i = -a) (hmax : ∃ i < 8, t i = a)
    (hd : ∀ i < 8, ∀ j < 8, t i - t j ≤ (small (delta i j) : ℝ)) :
    4 ≤ ((range 8).filter (fun i => a - t i ≤ 1)).card := by
  obtain ⟨k,hk,hm⟩ := hmax
  refine (neighbors k hk).1.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hb,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hb,?_⟩
  rw [← hm]
  exact unitEdge hd k i ⟨hk,mem_range.mp hb,he⟩

theorem nearLow {a : ℝ} (_ha : 0 ≤ a) (_ha1 : a ≤ 1) (t : ℕ → ℝ)
    (_ht : ∀ i < 8, |t i| ≤ a) (hmin : ∃ i < 8, t i = -a) (_hmax : ∃ i < 8, t i = a)
    (hd : ∀ i < 8, ∀ j < 8, t i - t j ≤ (small (delta i j) : ℝ)) :
    4 ≤ ((range 8).filter (fun i => a + t i ≤ 1)).card := by
  obtain ⟨k,hk,hm⟩ := hmin
  refine (neighbors k hk).2.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hb,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hb,?_⟩
  have v := unitEdge hd i k ⟨mem_range.mp hb,hk,he⟩
  rwa [hm,sub_neg_eq_add,add_comm] at v

#print axioms shape
#print axioms nearHigh
#print axioms nearLow
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
