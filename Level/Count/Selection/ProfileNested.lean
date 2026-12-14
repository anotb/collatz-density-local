module

public import Level.Count.Selection.ProfileRectangles

/-!
# From independent directions to a common expansion on nested prefixes

The last coordinate is separated first. The relation on the prefix
asserts that the remaining fiber expands at the requested last shift.
Thus it does not depend on the way the prefix norm is distributed.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open Finset

def Nested (x : ℕ → ℕ) (w : ℕ → ℝ) : ℕ → (ℕ → ℕ → Prop) → Prop
  | 0, R => R 0 0
  | g + 1, R =>
    ∃ L : ℕ → ℕ → Prop, Nested x w g L ∧
      ∀ a < 2 ^ x g, ∀ b < 2 ^ x g, L a b →
        Expands (shift (w (g + 1))) (range (2 ^ (x (g + 1) - x g)))
          (fun s t => R (pack (x g) (a,s)) (pack (x g) (b,t)))

variable {x : ℕ → ℕ} {g : ℕ} {w z : ℕ → ℝ} {c : ℝ} {R T : ℕ → ℕ → Prop}

theorem Nested.congr (h : Nested x w g R)
    (he : ∀ i, 1 ≤ i → i ≤ g → w i = z i) : Nested x z g R := by
  induction g generalizing R with
  | zero => exact h
  | succ g ih =>
    rw [Nested] at h ⊢
    obtain ⟨L,hL,hH⟩ := h
    rw [← he (g + 1) (by omega) le_rfl]
    exact ⟨L, ih hL (fun i hi hi' => he i hi (by omega)),hH⟩

theorem Nested.mono (h : Nested x w g R)
    (hm : ∀ a < 2 ^ x g, ∀ b < 2 ^ x g, R a b → T a b)
    (hx : ∀ i, 1 ≤ i → i ≤ g → x (i - 1) ≤ x i) : Nested x w g T := by
  cases g with
  | zero => exact hm 0 (by positivity) 0 (by positivity) h
  | succ g =>
    rw [Nested] at h ⊢
    obtain ⟨L,hL,hH⟩ := h
    refine ⟨L,hL,fun a ha b hb hab => (hH a ha b hb hab).mono ?_⟩
    intro s hs t ht hst
    have h' : x g ≤ x (g + 1) := hx (g + 1) (by omega) le_rfl
    have hpack (u v : ℕ) (hu : u < 2 ^ x g) (hv : v ∈ range (2 ^ (x (g + 1) - x g))) :
        pack (x g) (u,v) < 2 ^ x (g + 1) := by
      have hmem : (u,v) ∈ range (2 ^ x g) ×ˢ range (2 ^ (x (g + 1) - x g)) :=
        mem_product.mpr ⟨mem_range.mpr hu,hv⟩
      have hi := mem_range.mp ((pack_bij (x g) (x (g + 1) - x g)).mapsTo hmem)
      rwa [Nat.add_sub_of_le h'] at hi
    exact hm _ (hpack a s ha hs) _ (hpack b t hb ht) hst

theorem nested_disk (hx0 : x 0 = 0) (hx : ∀ i, 1 ≤ i → i ≤ g → x (i - 1) ≤ x i)
    (hc : 0 ≤ c) (h : ∀ w : ℕ → ℝ, (∀ i, 1 ≤ i → i ≤ g → 0 ≤ w i) →
      (∑ i ∈ range g, w (i + 1) ^ 2) ≤ c ^ 2 → Nested x w g R) :
    Expands (shift c) (range (2 ^ x g)) R := by
  induction g generalizing R c with
  | zero =>
    have hR : R 0 0 := h (fun _ => 0) (fun _ _ _ => le_rfl) (by simp [sq_nonneg])
    rw [hx0, pow_zero, range_one]
    intro U hu V hv huv
    rcases subset_singleton_iff.mp hu with rfl|rfl
    · simp
    have he := huv 0 (by simp) 0 (by simp) hR
    rw [Subset.antisymm hv (singleton_subset_iff.mpr he)]
    simp
  | succ g ih =>
    let m := x g
    let n := x (g + 1) - x g
    have hx' (i : ℕ) (hh : 1 ≤ i) (hi : i ≤ g) := hx i hh (by omega)
    have hlen : m + n = x (g + 1) := Nat.add_sub_of_le (hx (g + 1) (by omega) le_rfl)
    let S := range (2 ^ m)
    let T := range (2 ^ n)
    have hs : S.Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
    have ht : T.Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
    suffices he : Expands (shift c) (S ×ˢ T) (fun p q => R (pack m p) (pack m q)) by
      rw [← hlen]
      exact he.transport _ _ (pack_bij m n) (pack_bij m n) (fun _ _ _ _ h' => h')
    apply Disk.product hs ht hc
    intro a b ha hb hab
    let H (s t u v : ℕ) := R (pack m (s,u)) (pack m (t,v))
    let L (s t : ℕ) := Expands (shift b) T (H s t)
    refine ⟨L,H,?_,fun _ _ _ _ h' => h',fun _ _ _ _ _ _ _ _ _ h' => h'⟩
    apply ih hx' ha
    intro w hw hw'
    let z (i : ℕ) := if i = g + 1 then b else w i
    have he (i : ℕ) (_ : 1 ≤ i) (hi : i ≤ g) : z i = w i :=
      ite_eq_right (by omega)
    have hz (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ g + 1) : 0 ≤ z i := by
      unfold z
      split
      · exact hb
      exact hw i hi (by omega)
    have hz' : (∑ i ∈ range (g + 1), z (i + 1) ^ 2) ≤ c ^ 2 := by
      have he' : (∑ i ∈ range g, z (i + 1) ^ 2) = ∑ i ∈ range g, w (i + 1) ^ 2 := by
        refine sum_congr rfl fun i hi => ?_
        rw [he (i + 1) (by omega) (mem_range.mp hi)]
      rw [sum_range_succ, he', show z (g + 1) = b by simp [z]]
      exact (add_le_add hw' le_rfl).trans hab
    have hh := h z hz hz'
    rw [Nested, show z (g + 1) = b by simp [z]] at hh
    obtain ⟨L',hL,hH⟩ := hh
    exact (hL.congr he).mono hH hx'

end CollatzLocal.Narrow.Gauss
end
