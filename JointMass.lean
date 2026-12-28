module

public import JointData
public import Level.Dyadic.Bin

/-!
# Joint mass as a sum over intermediate times

For r+1 odd departures ending at the last bit, the penultimate
prefix of length n has exactly r ones. There are n.choose r possible
prefixes and every one has the same probability.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Joint

open Finset CollatzLocal.Binary CollatzPosDens.Level.FixedTime Five Active

set_option maxRecDepth 8192
attribute [local irreducible] block

variable {S T j r : ℕ}

noncomputable def prob (r n : ℕ) : ℝ := ((n-1).choose r : ℝ) * ((2 : ℝ)^n)⁻¹

private theorem fiber (h : S < T) (ht : T ∈ window (j+1))
    (hr : d (j+1) - d j = r+1) :
    #{v ∈ block j S | S + v.length = T} = (T-S-1).choose r := by
  let A := (allWords (T-S-1)).filter fun u => ones u = r
  have he : (block j S).filter (fun v => S + v.length = T) =
      A.image (fun u => u ++ [true]) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv,hl⟩ := mem_filter.mp hv
      obtain ⟨ho,ht',_⟩ := mem_block.mp hv
      obtain ⟨w,rfl⟩ := List.getLast?_eq_some_iff.mp ht'
      rw [List.length_append,List.length_singleton] at hl
      rw [ones_append,show ones [true] = 1 by rfl,hr] at ho
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_allWords.mpr (by omega),by omega⟩,rfl⟩
    intro hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨hl,ho⟩ := mem_filter.mp hw
    have hm := mem_allWords.mp hl
    have hh : S + (w ++ [true]).length = T := by
      rw [List.length_append,List.length_singleton];omega
    exact mem_filter.mpr ⟨mem_block.mpr ⟨by rw [ones_append,ho,hr];rfl,
      List.getLast?_eq_some_iff.mpr ⟨w,rfl⟩,by rw [hh];exact ht⟩,hh⟩
  rw [he,card_image_of_injective _ (fun _ _ he => List.append_cancel_right he)]
  exact bin_card _ _

theorem block_sum (h : ∀ T ∈ window (j+1), S < T)
    (hr : d (j+1) - d j = r+1) (F : ℕ → ℝ) :
    (∑ v ∈ block j S, ((2 : ℝ)^v.length)⁻¹ * F (S+v.length)) =
    ∑ T ∈ window (j+1), prob r (T-S) * F T := by
  rw [← sum_fiberwise_of_maps_to (s := block j S) (t := window (j+1))
    (g := fun v => S + v.length) (fun _ hv => (mem_block.mp hv).2.2)]
  refine sum_congr rfl fun T ht => ?_
  have he (v : BWord) (hv : v ∈ (block j S).filter fun v => S + v.length = T) :
      ((2 : ℝ)^v.length)⁻¹ * F (S+v.length) = ((2 : ℝ)^(T-S))⁻¹ * F T := by
    rw [← (mem_filter.mp hv).2,Nat.add_sub_cancel_left]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,fiber (h _ ht) ht hr,prob,mul_assoc]

theorem dates : window 0 = Icc 4088 4223 ∧ window 1 = Icc 4295 4469 ∧
    window 2 = Icc 4517 4732 ∧ d 1 - d 0 = 111+1 ∧ d 2 - d 1 = 119+1 := by
  obtain ⟨h₀,h₁,h₂,_,l₀,l₁,l₂,u₀,u₁,u₂⟩ := start_dates
  rw [window,window,window,h₀,h₁,h₂,l₀,l₁,l₂,u₀,u₁,u₂]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem second (ht : T ∈ window 1) :
    (∑ v ∈ block 1 T, ((2 : ℝ)^v.length)⁻¹) =
      ∑ U ∈ window 2, prob 119 (U-T) := by
  have h : ∀ U ∈ window (1+1), T < U := by
    intro U hu
    rw [dates.2.1,mem_Icc] at ht
    rw [show 1+1 = (2 : ℕ) by rfl,dates.2.2.1,mem_Icc] at hu
    omega
  simpa only [mul_one] using block_sum h dates.2.2.2.2 (fun _ => 1)

theorem pair (hs : S ∈ window 0) :
    bmass (tails 0 2 S) =
      ∑ T ∈ window 1, prob 111 (T-S) * ∑ U ∈ window 2, prob 119 (U-T) := by
  have h : ∀ T ∈ window (0+1), S < T := by
    intro T ht
    rw [dates.1,mem_Icc] at hs
    rw [show 0+1 = (1 : ℕ) by rfl,dates.2.1,mem_Icc] at ht
    omega
  rw [bmass,tails_sum (by decide : 0+1 ≤ 259),tails_sum (by decide : 0+0 ≤ 259)]
  simp only [tails,sum_singleton,List.length_nil,Nat.add_zero,Nat.zero_add,
    List.length_append,pow_add,mul_inv,← mul_sum,pow_zero,inv_one,one_mul]
  refine Eq.trans ?_ (block_sum h dates.2.2.2.1 (fun T => ∑ U ∈ window 2, prob 119 (U-T)))
  refine sum_congr rfl fun u hu => ?_
  exact congrArg (((2 : ℝ)^u.length)⁻¹ * ·) (second (mem_block.mp hu).2.2)

#print axioms block_sum
#print axioms pair

end CollatzLocal.Narrow.Fourth.Joint
end
