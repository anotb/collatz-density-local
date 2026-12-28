module
public import D37NoiseHead
public import Level.Five.HeadLiftDft
public import Level.Five.FiltersLowWord

/-! From a single native cylinder to the global Fourier normalization. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

variable {q : ℕ} {d : Datum}

def pinned (hq : 37 ≤ q) (f : ResidueGroup q → ℝ) : Prop :=
  ∀ y, f y ≠ 0 → residueReduction hq y = ↑address

theorem slice_total (hq : 37 ≤ q) (f : ResidueGroup q → ℝ) (hf : pinned hq f) :
    proj 37 f (↑address) = 3^37 * residueAvg q f := by
  rw [proj_of_single_fiber hq hf,residueReduction_natCast,ite_eq_left rfl]

theorem slice_bound (hq : 37 ≤ q) (f : ResidueGroup q → ℝ) (hf : ∀ z, 0 ≤ f z) :
    proj 37 f (↑address) ≤ 3^37 * residueAvg q f := by
  let g (z : ResidueGroup q) := if residueReduction hq z = ↑address then f z else 0
  have hp : pinned hq g := by
    intro z hz
    exact of_not_not fun h => hz (ite_eq_right h)
  have hle : ∀ z, g z ≤ f z := by
    intro z
    unfold g
    split
    · exact le_rfl
    exact hf z
  have he : proj 37 f (↑address) = proj 37 g (↑address) := by
    rw [proj_eq_fiberAvg hq,proj_eq_fiberAvg hq,fiberAvg,fiberAvg]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    have h := (mem_filter.mp hz).2
    rw [residueReduction_natCast] at h
    exact (ite_eq_left h).symm
  rw [he,slice_total hq g hp]
  exact mul_le_mul_of_nonneg_left (residueAvg_mono hle) (by positivity)

theorem centered_pin {hq : 37 ≤ q} {f : ResidueGroup q → ℝ} (hf : pinned hq f) :
    pinned hq (fun z => (detail 37 q f z)^2) := by
  intro z hz
  by_contra h
  have he : f z = 0 := Classical.byContradiction fun hh => h (hf z hh)
  change (detail 37 q f z)^2 ≠ 0 at hz
  rw [detail,proj_self,proj_of_single_fiber hq hf,ite_eq_right h,he,sub_self] at hz
  exact hz (by norm_num)

def density (d : Datum) (s i q : ℕ) (z : ResidueGroup q) :=
  3*2^65 * headDensity q (d.h+s) (heads d s i) i z

theorem heads_shape {s i : ℕ} {w : BWord} (hw : w ∈ heads d s i) (hd : 37 ≤ d.lo) :
    w.length = d.h+s ∧ ones w = i ∧ headResidue 37 w = ↑address := by
  classical
  obtain ⟨u,hu,him⟩ := mem_biUnion.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp him
  obtain ⟨hl,ho,_,_,_,ha⟩ := headsAt_mem.mp hu
  obtain ⟨hv,⟨h1,h2⟩,_⟩ := mem_filter.mp hv
  rw [List.length_append,hl,mem_allWords.mp hv,ones_append]
  exact ⟨rfl,le_antisymm h2 h1,(headResidue_append_low (hd.trans ho) v).trans ha⟩

theorem density_pin (hd : 37 ≤ d.lo) (hq : 37 ≤ q) (s i : ℕ) :
    pinned hq (density d s i q) := by
  intro y hy
  by_contra h
  have he : (((heads d s i).filter fun w => ones w = i).filter
      fun w => headResidue q w = y) = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨hw',he'⟩ := mem_filter.mp hw
    apply h
    rw [← he',residueReduction_headResidue]
    exact (heads_shape (mem_filter.mp hw').1 hd).2.2
  rw [density,headDensity,he,card_empty,Nat.cast_zero,mul_zero,mul_zero] at hy
  exact hy rfl

theorem density_at (hd : 37 ≤ d.lo) (s i q u : ℕ) :
    density d s i q (↑(site u)) = head d s i q u := by
  have he : (heads d s i).filter (fun w => ones w = i) = heads d s i :=
    filter_eq_self.mpr fun w hw => (heads_shape hw hd).2.1
  rw [density,headDensity,he,head,rate]
  simp only [hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  ring

#print axioms slice_total
#print axioms slice_bound
#print axioms density_pin
#print axioms density_at
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
