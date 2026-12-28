module

public import WideDrops

/-!
# The shifted terminal window

Shift the old window by 9190 odd departures to obtain the support
[-52000,188380] relative to the mean. Every included tip reaches
the crossing level.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Wide

open Finset CollatzPosDens.Level.FixedTime Five Active

open Book (Alive stopped stopped_weighted level level_eq hits hits_credit lastWindow lastCharge last_card)

attribute [local irreducible] central family

variable {A : Finset BWord} {α : BWord → ℝ} {N t j K : ℕ} {u : BWord}

noncomputable def finalMark (K : ℕ) := clockWindow (K+9190)

theorem final_test (K : ℕ) : ForecastTest (finalMark K) := clockWindow_test _

noncomputable def row (β : BWord → ℝ) (t j K : ℕ) (u : BWord) :=
  scale * β u * branch t (K - d j) u (finalMark K)

noncomputable def clipped (A : Finset BWord) (β : BWord → ℝ) (t j K : ℕ) :=
  ∑ u ∈ family A j, if u.length ∈ lastWindow j then row β t j K u else 0

noncomputable def pending (A : Finset BWord) (β : BWord → ℝ) (t j K : ℕ) :=
  ∑ u ∈ family A j, row β t j K u

theorem Date.lt (a : Date N t j) : d j < horizon N t :=
  (d_lt (by have := a.index; omega)).trans_le
    ((d_le (show j+1 ≤ j+3 by omega) (by have := a.index; omega)).trans a.low)

theorem Date.precision (a : Date N t j) : horizon N t - d j ≤ nextQ j :=
  Nat.sub_le_sub_right a.high _

private theorem last_credit (a : Date N t j) (hu : ones u = d j) {b : ℝ} (hb : b ≤ 1) :
    let K := horizon N t
    let q := K - d j
    scale * b * branch t q u (finalMark K) ≤
      scale * (∑ w ∈ hits N t j (2*(K+9190)+170000) q q u.length,
        Mid.credit t (q - ones w) (u ++ w)) := by
  let K := horizon N t
  let q := K - d j
  let V := central q (K+9190) u.length
  have hk : d j < K := a.lt
  have he : d j + q = K := Nat.add_sub_of_le hk.le
  have hf (v : BWord) (hv : v ∈ V) :
      v.length ≤ 2*(K+9190)+170000 ∧ ones v = q ∧ v.getLast? = some true ∧
      ∃ w, w <+: v ∧ w.getLast? = some true ∧ level N t j u.length ≤ Yv w := by
    obtain ⟨ho,hl,h₁,h₂⟩ := (mem_central (q := q) (K := K+9190) (S := u.length)).mp hv
    refine ⟨by omega,ho,hl,v,List.prefix_refl _,hl,?_⟩
    rw [level_eq N t hu,sub_le_iff_le_add', ← Yv_append,Yv,ones_append,hu,ho,he,
      List.length_append,Nat.cast_add]
    have ht : 2 * (K : ℝ) ≤ u.length + (v.length : ℝ) + 52000 := by
      exact_mod_cast (show 2 * K ≤ u.length + v.length + 52000 by omega)
    have hg : crossingLevel N t + 52000 ≤ clockGamma * K := horizon_le N t
    rw [clockGamma] at hg
    linarith only [ht,hg]
  have hm := hits_credit (u := u) (t := t) (le_refl q) hf
  have hz (v : BWord) : Mid.credit t 0 v = rawTerm t v := by
    simp [Mid.credit, CollatzPosDens.refDensity]
  simp only [Nat.sub_self, hz] at hm
  change scale * b * branch t q u (finalMark K) ≤ _
  rw [branch,finalMark,append_window (Nat.sub_pos_of_lt hk)]
  exact mul_le_mul (mul_le_of_le_one_right scale_pos.le hb)
    hm (sum_nonneg fun _ _ => rawTerm_nonneg _ _) scale_pos.le

theorem Date.last (a : Date N t j) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t) :
    Receipt 80000000 N t (d j) (horizon N t)
      (clipped A (stopped A α N t) t j (horizon N t)) (0.376 * lastCharge j) := by
  have hj := a.index
  let K := horizon N t
  let q := K - d j
  have he : d j + q = K := Nat.add_sub_of_le a.lt.le
  have hw : lastWindow j ⊆ window j := by
    intro S h
    rw [lastWindow,mem_Icc] at h
    rw [mem_window]
    omega
  rw [← last_card (by omega : j < 256)]
  unfold clipped
  have hstep := stage (D := 2*(K+9190)+170000) hA ht hj (le_refl q)
    a.precision he.le hw (f := fun u => if u.length ∈ lastWindow j then
      row (stopped A α N t) t j K u else 0)
  rw [he] at hstep
  refine hstep ?_
  intro u hu
  by_cases hl : u.length ∈ lastWindow j
  · rw [ite_eq_left hl]
    by_cases ha : Alive N t u
    · rw [ite_eq_left (And.intro ha hl)]
      exact last_credit a (family_shape hA (by omega) hu).1
        (stopped_weighted hA hα N t j (by omega) u hu).2
    rw [ite_eq_right (fun h => ha h.1),row,stopped,ite_eq_right ha,mul_zero,zero_mul]
  rw [ite_eq_right hl,ite_eq_right (fun h => hl h.2)]

#print axioms Date.last

end CollatzLocal.Narrow.Fourth.Wide
end
