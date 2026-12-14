module

public import Level.Count.Comparison.MidPad
public import Level.Count.Comparison.MidBranch
public import Level.Count.Comparison.MidLoss
public import Level.Count.Comparison.LateSeedLift

/-!
# First crossings inside one generation

Families in different generations may overlap. We only extract starts
inside one generation, using prefix-freeness both at the parent odd count
and at the first passage after each parent.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Mid

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {N t d h q D : ℕ} {u w : BWord} {U : Finset BWord} {I : Finset ℕ}

noncomputable def level (N t d S : ℕ) : ℝ :=
  clockLevel N t - 68 - ((S : ℝ) - (d : ℝ) * L3)

noncomputable def hit (N t d D h q : ℕ) (u : BWord) : Finset BWord :=
  tips (level N t d u.length) D h q

theorem level_eq (N t : ℕ) (hu : ones u = d) :
    level N t d u.length = clockLevel N t - 68 - Yv u := by
  rw [level, Yv, hu]

theorem prefix_hit (hp : BPrefixFree U) (N t d D h q : ℕ) :
    BPrefixFree (U.biUnion fun u => (hit N t d D h q u).image fun w => u ++ w) := by
  intro a ha b hb hab
  obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp ha
  obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv'
  have he : u = v := by
    rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hab)
        (List.prefix_append v z) with ht|ht
    · exact hp _ hu _ hv ht
    exact (hp _ hv _ hu ht).symm
  subst v
  have hwz : w <+: z := by
    obtain ⟨a,ha⟩ := hab
    rw [List.append_assoc] at ha
    exact ⟨a,List.append_cancel_left ha⟩
  exact congrArg (u ++ ·) (tips_free (level N t d u.length) D h q w hw z hz hwz)

/-- A terminal first crossing with a nonzero, nonexceptional continuation
has an integral unit source and can be padded. -/
private theorem can_pad (hu : ones u = d) (hw : w ∈ hit N t d D h q u)
    (hoff : (boff (u ++ w) : ℝ) ≤ 0.95)
    (hbudget : clockGamma * ((d : ℝ) + h) ≤ clockLevel N t + 70382)
    (h1 : ovs w (level N t d u.length) ≤ 64)
    (h2 : 0 < credit t (q - ones w) (u ++ w)) : Crossing N t (u ++ w) := by
  obtain ⟨_,hf,hc,hl⟩ := mem_tips.mp hw
  have hq : ones w < q := hl.resolve_right (not_lt.mpr h1)
  have hv : BValid (t : ℚ) (u ++ w) := by
    by_contra hn
    simp [credit, rawTerm, hn] at h2
  have hρ : 0 < refDensity (q - ones w)
      ((bsrc (u ++ w) t).num : ResidueGroup (q - ones w)) :=
    pos_of_mul_pos_right h2 (rawTerm_nonneg _ _)
  have hlo := hf.2.1
  rw [level_eq N t hu] at hlo
  rw [ovs, level_eq N t hu] at h1
  have hy : clockLevel N t - 68 ≤ Yv (u ++ w) := by
    rw [Yv_append]
    linarith only [hlo]
  refine ⟨hv, source_unit (by omega) hρ, hoff, hy, ?_, ?_⟩
  · rw [Yv_append]
    linarith only [h1]
  have hl' : (ones (u ++ w) : ℝ) ≤ (d : ℝ) + h := by
    exact_mod_cast (show ones (u ++ w) ≤ d + h by rw [ones_append, hu]; omega)
  have hm := (mul_le_mul_of_nonneg_left hl' clockGamma_pos.le).trans hbudget
  unfold clockGamma at hm
  unfold Yv at hy
  linarith only [hm,hy]

private theorem split_credit (hh : h ≤ q)
    (hu : ones u = d) (hw : w ∈ hit N t d D h q u)
    (hoff : (boff (u ++ w) : ℝ) ≤ 0.95)
    (hbudget : clockGamma * ((d : ℝ) + h) ≤ clockLevel N t + 70382) :
    credit t (q - ones w) (u ++ w) ≤ 2 ^ 110 * saved N t (u ++ w) +
      rawTerm t u * bT q (q - ones w) w (fee (level N t d u.length) q w)
        ((bsrc u t).num : ResidueGroup q) := by
  have hq := (mem_tips.mp hw).2.2.1.trans hh
  rw [← transfer_raw (by omega)]
  have hs : 0 ≤ 2 ^ 110 * saved N t (u ++ w) :=
    mul_nonneg (by positivity) (saved_nonneg _ _ _)
  have hr := rawTerm_nonneg (t : ℚ) (u ++ w)
  have hfee : 0 ≤ rawTerm t (u ++ w) *
      fee (level N t d u.length) q w ((bsrc (u ++ w) t).num : ResidueGroup (q - ones w)) := by
    apply mul_nonneg hr
    unfold fee
    split
    · exact refDensity_nonneg _ _
    positivity
  rcases le_or_gt (credit t (q - ones w) (u ++ w)) 0 with hz|hz
  · exact hz.trans (add_nonneg hs hfee)
  by_cases hbig : 64 < ovs w (level N t d u.length)
  · rw [fee, ite_eq_left hbig]
    exact le_add_of_nonneg_left hs
  let r := refDensity (q - ones w) ((bsrc (u ++ w) t).num : ResidueGroup (q - ones w))
  rcases le_or_gt r (2 ^ 110) with hsmall|hlarge
  · have hp := can_pad hu hw hoff hbudget (not_lt.mp hbig) hz
    refine le_trans ?_ (le_add_of_nonneg_right hfee)
    rw [saved, ite_eq_left hp, mul_comm (2 ^ 110 : ℝ)]
    have he : rawTerm t (u ++ w) = (bwt (u ++ w) : ℝ) := ite_eq_left hp.valid
    rw [← he]
    exact mul_le_mul_of_nonneg_left hsmall hr
  refine le_trans ?_ (le_add_of_nonneg_left hs)
  rw [fee, ite_eq_right hbig]
  refine mul_le_mul_of_nonneg_left ?_ hr
  change r ≤ r ^ 2 / 2 ^ 110
  rw [le_div_iff₀ (by positivity), sq]
  exact mul_le_mul_of_nonneg_left hlarge.le (refDensity_nonneg _ _)

private theorem tax_all
    (hE : ∀ m ≤ q, residueAvg m (fun y => refDensity m y ^ 2) ≤ 2 ^ 66)
    (hh : h ≤ q)
    (hu : ∀ u ∈ U, ones u = d ∧ u.length ∈ I ∧ Yv u < clockLevel N t - 68)
    (hI : I.card ≤ 2 ^ 23)
    (hs : ∀ S ∈ I, Spaced q (1 / (3 * 2 ^ 65)) t (U.filter fun u => u.length = S)) :
    (3 * 2 ^ 65) * (∑ u ∈ U, rawTerm t u *
      tax (level N t d u.length) q (hit N t d D h q u)
        ((bsrc u t).num : ResidueGroup q)) ≤ 1 / 2 ^ 20 := by
  rw [← sum_fiberwise_of_maps_to (s := U) (t := I) (g := List.length)
    (fun u h => (hu _ h).2.1), mul_sum]
  calc
    _ ≤ ∑ _S ∈ I, ((1 : ℝ) / 2 ^ 64 + 1 / 2 ^ 44) := by
      refine sum_le_sum fun S hS => ?_
      rcases (U.filter fun u => u.length = S).eq_empty_or_nonempty with he|⟨u,hmem⟩
      · rw [he,sum_empty,mul_zero]
        positivity
      have hm : u ∈ U := (mem_filter.mp hmem).1
      have he : u.length = S := (mem_filter.mp hmem).2
      subst S
      have hl : 0 < level N t d u.length := by
        rw [level_eq N t (hu _ hm).1]
        exact sub_pos.mpr (hu _ hm).2.2
      have hw (w : BWord) (hw : w ∈ hit N t d D h q u) : IsFP (level N t d u.length) w ∧
          ones w ≤ q := ⟨(mem_tips.mp hw).2.1,(mem_tips.mp hw).2.2.1.trans hh⟩
      refine le_trans ?_ (slice_tax hE hl hw (hs u.length hS))
      apply le_of_eq
      apply congrArg ((3 * 2 ^ 65 : ℝ) * ·)
      refine sum_congr rfl fun a ha => ?_
      unfold hit
      rw [(mem_filter.mp ha).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hc : (I.card : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hI
      linarith only [hc]

theorem hit_bound (hN : 0 < N) (ht : 0 < t) (hL : 322071 ≤ clockLevel N t)
    (bad : ¬ VisitPack N t)
    (hE : ∀ m ≤ q, residueAvg m (fun y => refDensity m y ^ 2) ≤ 2 ^ 66)
    (hh : h ≤ q) (hbudget : clockGamma * ((d : ℝ) + h) ≤ clockLevel N t + 70382)
    (hp : BPrefixFree U)
    (hu : ∀ u ∈ U, ones u = d ∧ u.length ∈ I ∧ Yv u < clockLevel N t - 68)
    (hoff : ∀ u ∈ U, ∀ w : BWord, ones w ≤ h → (boff (u ++ w) : ℝ) ≤ 0.95)
    (hI : I.card ≤ 2 ^ 23)
    (hs : ∀ S ∈ I, Spaced q (1 / (3 * 2 ^ 65)) t (U.filter fun u => u.length = S)) :
    (3 * 2 ^ 65) * (∑ u ∈ U, ∑ w ∈ hit N t d D h q u,
      credit t (q - ones w) (u ++ w)) ≤ 0.00001 := by
  have hm := saved_bound hN ht hL bad (prefix_hit hp N t d D h q)
  rw [seed_prefix_sum hp] at hm
  have hx := tax_all (D := D) hE hh hu hI hs
  have hs' (u : BWord) (hu' : u ∈ U) :
      (∑ w ∈ hit N t d D h q u, credit t (q - ones w) (u ++ w)) ≤
      2 ^ 110 * (∑ w ∈ hit N t d D h q u, saved N t (u ++ w)) +
      rawTerm t u * tax (level N t d u.length) q (hit N t d D h q u)
        ((bsrc u t).num : ResidueGroup q) := by
    rw [tax,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun w hw => split_credit hh (hu _ hu').1 hw
      (hoff _ hu' w (mem_tips.mp hw).2.2.1) hbudget
  have hb := sum_le_sum hs'
  rw [sum_add_distrib,← mul_sum] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 3 * 2 ^ 65)).trans ?_
  rw [mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 ^ 110))
    (by positivity : (0 : ℝ) ≤ 3 * 2 ^ 65)) hx).trans ?_
  rw [show 266 = 133 + 133 by decide, pow_add]
  norm_num

end CollatzLocal.Narrow.Mid
end
