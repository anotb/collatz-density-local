module

public import Level.Count.Tree.TreePath
public import Level.Count.Tree.TreeEntropy

/-!
# Truncating the tree by the odd-step count

All cut points belong to one antichain. The cut includes early stops
at exhausted odd-step budgets as well as the first crossings. Keeping
both types in the same set gives a single bound for their total error.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open FourRoute Finset CollatzPosDens.Level.FixedTime

/-- Upper bounds on the amount of mass that can arrive at each integer. -/
structure Capacity (X : ℕ) (w : ℕ → ℝ) (B : ℝ) : Prop where
  root : 1 ≤ w 5
  crossing : ∀ x : ℕ, x % 3 = 2 → X ≤ 4 * x → w x ≤ B
  step : ∀ x : ℕ, x % 3 = 2 → 4 * x < X →
    w x ≤ w (4 * x) ∨ ∃ y q, Second x y ∧ 1 / 220 ≤ q ∧ q < 1 ∧
      w x * q ≤ w (4 * x) ∧ w x * (1 - q) ≤ w y

def crossed (X : ℕ) (U : Finset ℕ) : Finset ℕ := U.filter fun u => X ≤ 4 * u

noncomputable def reward (X D : ℕ) (B : ℝ) (U : Finset ℕ) : ℝ :=
  (U.card : ℝ) / X + 0.0285 * D * B * (crossed X U).card

variable {X D x j E : ℕ} {w : ℕ → ℝ} {m B : ℝ} {U V : Finset ℕ}

private theorem reward_union (h : Disjoint U V) :
    reward X D B (U ∪ V) = reward X D B U + reward X D B V := by
  have hd : Disjoint (crossed X U) (crossed X V) :=
    h.mono (filter_subset _ _) (filter_subset _ _)
  have he : crossed X (U ∪ V) = crossed X U ∪ crossed X V := by
    simp only [crossed, filter_union]
  rw [reward, reward, reward, he, card_union_of_disjoint h, card_union_of_disjoint hd,
    Nat.cast_add, Nat.cast_add, add_div]
  ring

private theorem reward_stop (hx : 0 < X) (hm : 0 < m) (hj : j ≤ D)
    (h : X ≤ 4 * x → m ≤ B) (ht : j = 0 ∨ X ≤ 4 * x) :
    budget X j m ≤ reward X D B {x} := by
  refine (budget_stop hx hm).trans ?_
  by_cases hu : X ≤ 4 * x
  · have hb := mul_le_mul_of_nonneg_left
      (mul_le_mul (Nat.cast_le.mpr hj) (h hu) hm.le (Nat.cast_nonneg D)) (by norm_num : (0:ℝ) ≤ 0.0285)
    simp only [reward, crossed, filter_singleton, ite_eq_left hu, card_singleton,
      Nat.cast_one, mul_one]
    linarith only [hb]
  · simp [reward, crossed, filter_singleton, hu, ht.resolve_right hu]

private theorem build (c : Capacity X w B) (l : ℕ) :
    ∀ x j E : ℕ, ∀ m : ℝ, x < X → x % 3 = 2 → j ≤ D → Trace 5 x (D-j) E →
      0 < m → m ≤ w x → j * X + (X-x) ≤ l →
      ∃ U : Finset ℕ, Cut X D x U ∧ budget X j m ≤ reward X D B U := by
  induction l with
  | zero =>
    intro x j E m hx _ _ _ _ _ hlen
    omega
  | succ l ih =>
    intro x j E m hx hu hj tr hm hc hlen
    by_cases stop : j = 0 ∨ X ≤ 4 * x
    · exact ⟨{x}, Cut.single hx hu (Nat.sub_le _ _) tr,
        reward_stop (by omega) hm hj (fun h => hc.trans (c.crossing x hu h)) stop⟩
    have hs : 4 * x < X := by omega
    have hp : Trace 5 (4 * x) (D-j) (E+2) := tr.doubles 2
    have pr (p : ℝ) (h : 0 < p) (hu' : p ≤ w (4 * x)) :=
      ih (4 * x) j (E+2) p hs (by omega) hj hp h hu' (by omega)
    rcases c.step x hu hs with h | ⟨y,q,s,hq,hq',hp',hy'⟩
    · obtain ⟨A,hA,hb⟩ := pr m hm (hc.trans h)
      exact ⟨A,hA.up (principal_leads x),hb⟩
    have hq0 : 0 < q := by linarith only [hq]
    have hr0 : 0 < 1-q := sub_pos.mpr hq'
    obtain ⟨A,hA,ha⟩ := pr _ (mul_pos hm hq0) ((mul_le_mul_of_nonneg_right hc hq0.le).trans hp')
    obtain ⟨e,hy⟩ := s.trace
    have hytr : Trace 5 y (D-(j-1)) (E+e) := by
      rw [show D-(j-1) = D-j+1 by omega]
      exact tr.trans hy
    have shorter : (j-1)*X + (X-y) ≤ l := by
      have hj' : j = j-1+1 := by omega
      have hmul : j * X = (j-1)*X + X := by
        conv_lhs => rw [hj']
        rw [Nat.succ_mul]
      omega
    obtain ⟨V,hV,hv⟩ := ih y (j-1) (E+e) (m * (1 - q)) (s.lt hs) s.1 (by omega)
      hytr (mul_pos hm hr0) ((mul_le_mul_of_nonneg_right hc hr0.le).trans hy') shorter
    obtain ⟨hd,hcut⟩ := hA.join hV s ⟨E,trace_leads tr⟩
    have hsplit := budget_split (j := j-1) (by omega : 0 < X) hm hq hq'
    rw [show j-1+1 = j by omega] at hsplit
    exact ⟨A ∪ V,hcut, (hsplit.trans (add_le_add ha hv)).trans_eq (reward_union hd).symm⟩

theorem cut_bound (c : Capacity X w B) (hx : 5 < X) (D : ℕ) :
    ∃ A : Finset ℕ, (∀ x ∈ A, x < X ∧ X ≤ 4 * x ∧ ¬3 ∣ x ∧ ∃ j ≤ D, ∃ e, Trace 5 x j e) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ z i j, tmap^[i] z = x → tmap^[j] z = y → x = y) ∧
      0.0285 * D - Real.log X ≤ 1 + 0.0285 * D * B * (A.card : ℝ) := by
  have h : Trace 5 5 (D-D) 0 := by rw [Nat.sub_self]; exact Trace.refl (by decide)
  obtain ⟨U,hu,hb⟩ := build (D := D) c (D*X+(X-5)) 5 D 0 1 hx (by decide)
    le_rfl h (by norm_num) c.root le_rfl
  have sub : crossed X U ⊆ U := filter_subset _ _
  refine ⟨crossed X U, ?_, ?_, ?_⟩
  · intro x hx'
    exact ⟨hu.below x (sub hx'),(mem_filter.mp hx').2,hu.paths x (sub hx')⟩
  · intro x hx' y hy z i j hi hj
    exact hu.apart x (sub hx') y (sub hy) z ⟨i,hi⟩ ⟨j,hj⟩
  · have hs : U ⊆ range X := fun u h => mem_range.mpr (hu.below u h)
    have hcard : (U.card : ℝ) ≤ X := by
      exact_mod_cast ((card_le_card hs).trans_eq (card_range X))
    have hdiv : (U.card : ℝ) / X ≤ 1 :=
      (div_le_one (by exact_mod_cast (show 0 < X by omega))).mpr hcard
    simp only [budget, reward, mul_one, one_mul] at hb
    exact hb.trans (add_le_add hdiv le_rfl)

end CollatzLocal.Narrow
end
