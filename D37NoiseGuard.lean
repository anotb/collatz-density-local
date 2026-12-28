module
public import D37NoiseChain

/-! Extending the safety test in the suffix is monotone, even with all eight
terminal count windows retained. Its exact mean loss is charged only once. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

variable {s t : ℕ} {d : Datum}

theorem safe_shorter {x : ℝ} (v : BWord) (hst : s≤t)
    (h : safe x (v.take t)) : safe x (v.take s) := by
  induction v generalizing s t x with
  | nil => simpa using h
  | cons b v ih =>
    cases s with
    | zero => exact safe_start h
    | succ s =>
      cases t with
      | zero => omega
      | succ t =>
        cases b
        · rw [List.take_succ_cons,safe] at h ⊢
          exact ⟨h.1,ih (by omega) h.2⟩
        rw [List.take_succ_cons,safe] at h ⊢
        exact ⟨h.1,ih (by omega) h.2⟩

open scoped Classical in
def suffix (d : Datum) (s : ℕ) (k : Fin 8) (u : BWord) :=
  (allWords (rest d.h k)).filter fun v =>
    ((Calendar.first k).low ≤ ones u + ones v ∧ ones u + ones v ≤ (Calendar.first k).high) ∧
    safe (factor d.h (ones u)) (v.take s)

def front (d : Datum) (s : ℕ) (k : Fin 8) :=
  (headsAt d.origin d.h d.lo d.hi).biUnion fun u => (suffix d s k u).image fun v => u++v

def live (d : Datum) (s : ℕ) : Forecast :=
  fun z => (1/8)*∑ k, Active.scale*refHead 1560 (front d s k) z

theorem included (d : Datum) (k : Fin 8) (hst : s≤t) :
    front d t k ⊆ front d s k := by
  classical
  intro w hw
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨hl,hr,hs⟩ := mem_filter.mp hv
  exact mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨v,mem_filter.mpr
    ⟨hl,hr,safe_shorter v hst hs⟩,rfl⟩⟩

theorem includes_full (d : Datum) (s : ℕ) (k : Fin 8) :
    family d.origin d.h d.lo d.hi k ⊆ front d s k := by
  classical
  intro w hw
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨hl,hr,hs⟩ := mem_filter.mp hv
  have hs' := safe_shorter v (Nat.le_max_left s v.length)
    (by rw [List.take_of_length_le (Nat.le_max_right s v.length)]; exact hs :
      safe (factor d.h (ones u)) (v.take (max s v.length)))
  exact mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨v,mem_filter.mpr ⟨hl,hr,hs'⟩,rfl⟩⟩

theorem ref_mono {A B : Finset BWord} (h : A ⊆ B) (z : Z) :
    refHead 1560 A z ≤ refHead 1560 B z := by
  unfold refHead headLaw
  exact sum_le_sum_of_subset_of_nonneg h
    fun _ _ _ => bT_nonneg (fun _ => refDensity_nonneg _ _) _

theorem duration (d : Datum) (hst : s≤t) (z : Z) : live d t z ≤ live d s z := by
  unfold live
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (ref_mono (included d k hst) z)
      (by unfold Active.scale; positivity)) (by norm_num)

theorem dominates (d : Datum) (s : ℕ) (z : Z) :
    signal d.origin d.h d.lo d.hi z ≤ live d s z := by
  unfold live signal
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (ref_mono (includes_full d s k) z)
      (by unfold Active.scale; positivity)) (by norm_num)

theorem front_spec (hl : 37 ≤ d.lo) {k : Fin 8} {w : BWord} (hw : w ∈ front d s k) :
    37 ≤ ones w ∧ ones w ≤ 1560 ∧ headResidue 37 w = ↑address := by
  classical
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨_,h1,_,_,_,ha⟩ := headsAt_mem.mp hu
  obtain ⟨_,⟨_,h2⟩,_⟩ := mem_filter.mp hv
  rw [ones_append]
  exact ⟨by omega,h2.trans (Calendar.first_bound k).1.le,
    (headResidue_append_low (hl.trans h1) v).trans ha⟩

theorem front_mean (hl : 37 ≤ d.lo) (s : ℕ) (k : Fin 8) :
    native (fun z => Active.scale*refHead 1560 (front d s k) z) =
      scale*bmass (front d s k) := by
  rw [native,proj_const_mul,refHead]
  unfold headLaw
  rw [proj_sum 37 _ (fun w => bT 1560 (1560-ones w) w (refDensity (1560-ones w))),bmass]
  simp only [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hlo,hhi,ha⟩ := front_spec hl hw
  rw [proj_bT_low hlo (by omega : 1560-ones w+ones w ≤ 1560),residueReduction_natCast,ha,
    ite_eq_left rfl,residueAvg_refDensity,scale,Active.scale]
  ring

theorem front_cap (d : Datum) (s : ℕ) (k : Fin 8) :
    scale*bmass (front d s k) ≤ rawAt d.origin d.h d.lo d.hi (slot d.h k) := by
  classical
  have hf : BPrefixFree (headsAt d.origin d.h d.lo d.hi) :=
    bPrefixFree_of_length (n:=d.h) (fun _ hw => (headsAt_mem.mp hw).1)
  rw [rawAt,front,bmass,seed_prefix_sum hf]
  apply mul_le_mul_of_nonneg_left _ Seed.scale_pos.le
  refine sum_le_sum fun u hu => ?_
  rw [slot,chance,nativeAvg,div_div,← pow_add,suffix,sum_filter,sum_div]
  refine sum_le_sum fun v hv => ?_
  rw [List.length_append,(headsAt_mem.mp hu).1,mem_allWords.mp hv,Nat.add_comm]
  split_ifs <;> first | exact le_rfl | positivity | grind

theorem cost (hl : 37 ≤ d.lo) (hd : 136 ≤ d.h) (s : ℕ) :
    native (live d s)-native (signal d.origin d.h d.lo d.hi) ≤ fee d.h d.lo d.hi := by
  have hf (k : Fin 8) :
      proj 37 (fun z => Active.scale*refHead 1560 (front d s k) z) (↑address) -
      proj 37 (fun z => Active.scale*refHead 1560 (family d.origin d.h d.lo d.hi k) z)
        (↑address) ≤ fee d.h d.lo d.hi := by
    change native (fun z => Active.scale*refHead 1560 (front d s k) z)-_ ≤ _
    rw [front_mean hl, family_mean hl]
    have hb := guarded_lower (ξ:=d.origin) (L:=d.lo) (U:=d.hi)
      (n:=rest d.h k) (l:=(Calendar.first k).low) (r:=(Calendar.first k).high) hd
    change rawAt d.origin d.h d.lo d.hi (slot d.h k)-fee d.h d.lo d.hi ≤
      scale*bmass (family d.origin d.h d.lo d.hi k) at hb
    linarith only [hb, front_cap d s k]
  have hh := sum_le_sum (s:=univ) (fun k _ => hf k)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat] at hh
  unfold native live signal
  rw [proj_const_mul,proj_const_mul,
    proj_sum 37 univ (fun k z => Active.scale*refHead 1560 (front d s k) z),
    proj_sum 37 univ (fun k z => Active.scale*refHead 1560 (family d.origin d.h d.lo d.hi k) z)]
  linarith only [hh]

#print axioms duration
#print axioms dominates
#print axioms cost
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
