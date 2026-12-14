module

public import Level.Count.Comparison.MidFrame
public import Level.Count.Comparison.MidBook
public import Level.Count.Comparison.LateWindow

/-!
# First passage in a final clock window

The marked test is the finite sum over suffixes of a fixed odd count.
Every surviving suffix crosses the target. If it first crosses on
its final letter, the jump is charged as an overshoot.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Mid

open Finset CollatzPosDens.Level.FixedTime Five Active
open CollatzPosDens (ResidueGroup)

variable {A : Finset BWord} {α : BWord → ℝ} {N t K j : ℕ} {u v : BWord}

private theorem central_tip (hu : ones u = d j) (hk : d j ≤ K)
    (hK : clockLevel N t + 70381 ≤ clockGamma * K)
    (hv : ones v = K - d j ∧ v.getLast? = some true ∧
      2 * K ≤ u.length + v.length + 70380 ∧ u.length + v.length ≤ 2 * K + 170000) :
    v.length ≤ 2 * K + 170000 ∧ ones v = K - d j ∧ v.getLast? = some true ∧
    level N t (d j) u.length ≤ Yv v ∧
    64 < ovs v (level N t (d j) u.length) := by
  obtain ⟨hc,hl,ha,hD⟩ := hv
  refine ⟨(Nat.le_add_left v.length u.length).trans hD,hc,hl,?_⟩
  have he : ones (u ++ v) = K := by rw [ones_append,hu,hc,Nat.add_sub_of_le hk]
  have hh : clockLevel N t + 1 ≤ Yv (u ++ v) := by
    have ha' : 2 * (K : ℝ) ≤ u.length + (v.length : ℝ) + 70380 := by exact_mod_cast ha
    rw [Yv,he,List.length_append,Nat.cast_add]
    unfold clockGamma at hK
    linarith only [ha',hK]
  rw [level_eq N t hu, ovs]
  rw [Yv_append] at hh
  exact ⟨by linarith only [hh], by linarith only [hh]⟩

/-- The enumeration of the duration window only enters via its membership criterion. -/
private theorem window_bound {b : ℝ} (hb : b ≤ 1) (hp : ones u = d j) (hd : d j ≤ K)
    (hK : clockLevel N t + 70381 ≤ clockGamma * K)
    (V : Finset BWord)
    (hV : ∀ v, v ∈ V ↔ ones v = K - d j ∧ v.getLast? = some true ∧
      2 * K ≤ u.length + v.length + 70380 ∧ u.length + v.length ≤ 2 * K + 170000) :
    scale * b * (∑ v ∈ V, rawTerm t (u ++ v)) ≤
      scale * (∑ w ∈ hit N t (d j) (2 * K + 170000) (K - d j) (K - d j) u,
        credit t (K - d j - ones w) (u ++ w)) := by
  have h := crossing_le (u := u) (t := t) (D := 2 * K + 170000)
    (ℓ := level N t (d j) u.length) (le_refl (K - d j)) (W := V) (fun v hv => by
      obtain ⟨hvD,hc,hlast,hy,ho⟩ := central_tip (v := v) hp hd hK ((hV v).mp hv)
      exact ⟨hvD,hc,hlast,hy,.inr ho⟩)
  rw [Nat.sub_self] at h
  have he (v : BWord) : credit t 0 v = rawTerm t v := by
    simp [credit, CollatzPosDens.refDensity]
  simp only [he] at h
  exact mul_le_mul (mul_le_of_le_one_right scale_pos.le hb)
    h (sum_nonneg fun _ _ => rawTerm_nonneg _ _) scale_pos.le

theorem Input.last_bound (a : Input A N t) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (hj : j < 253) (hl : d (j + 3) ≤ K) (hu : K ≤ d (j + 4))
    (hK : clockLevel N t + 70381 ≤ clockGamma * K)
    (hK' : clockGamma * K ≤ clockLevel N t + 70382) :
    (∑ u ∈ family A j, scale * stop A α N t u * rawTerm t u *
      suffixLaw (K - d j) u.length (clockWindow K) ((bsrc u t).num : ResidueGroup (K - d j)))
      ≤ 0.00001 := by
  have hd : d j < K :=
    lt_of_lt_of_le (d_lt (by omega : j < 259))
      ((d_le (show j + 1 ≤ j + 3 by omega) (by omega)).trans hl)
  have hq : K - d j ≤ nextQ j := Nat.sub_le_sub_right hu _
  have hb : clockGamma * ((d j : ℝ) + (K - d j : ℕ)) ≤ clockLevel N t + 70382 := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hd.le]
    exact hK'
  refine a.stage (D := 2 * K + 170000) hj le_rfl hq hb ?_
  intro u hm
  rw [mul_assoc (scale * stop A α N t u), append_window (Nat.sub_pos_of_lt hd)]
  split
  · have hp := (family_shape a.seed (by omega) hm).1
    exact window_bound (stop_weighted a.seed hα N t j (by omega) u hm).2 hp hd.le hK
      (central (K - d j) K u.length) fun v =>
        mem_central (q := K - d j) (K := K) (S := u.length) (v := v)
  · rename_i hn
    have hz : ¬ live A N t u :=
      fun h => hn (h j (by omega) u hm (List.prefix_refl _))
    rw [stop, ite_eq_right hz, mul_zero,zero_mul]

end CollatzLocal.Narrow.Mid
end
