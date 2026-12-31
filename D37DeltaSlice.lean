module
public import D37SummitStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import D37PassHigh
public import Mathlib.Data.Int.Interval
public import Level.Five.GateNarrowLiftBlock

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open Real

theorem real_pow {t n d p : ℕ} (hp : p ≠ 0) :
    t^p * 2^d ≤ n^p ↔
    (t:ℝ) ≤ (n:ℝ) * (2:ℝ)^(-(d:ℝ) / (p:ℝ)) := by
  rw [neg_div,Real.rpow_neg (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  conv_rhs => rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hp]
  conv_rhs => rw [mul_pow,← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast]
  norm_cast

theorem scaled_real {t n d : ℕ} :
    t^65536 * 2^d ≤ n^65536 ↔
    (t:ℝ) ≤ (n:ℝ) * (2:ℝ)^(-(d:ℝ) / 65536) := by
  simpa only [Nat.cast_ofNat] using (real_pow (t:=t) (n:=n) (d:=d) (by decide : 65536 ≠ 0))

#print axioms scaled_real

def period (q R : ℕ) := 3^(q+R-1)

structure Slice (G : Finset ℕ) (q R C d z : ℕ) (U : Finset ℕ) : Prop where
  low : z < 3^14
  unit : ¬ 3 ∣ z
  support : U ⊆ range (period q R)
  failed : ∀ X ∈ U, ¬ Routed G q (R+13) C (z+3^14*X)
  mass : (period q R : ℝ) * 2^(-(d:ℝ)/65536) < U.card

variable {G U : Finset ℕ} {q R C d z m e : ℕ} {L : Finset ℤ}

theorem fixed_slice (hq : 0 < q) (h : ¬ Deficit G q (R+13) C d) :
    ∃ z U, Slice G q R C d z U := by
  classical
  unfold Deficit at h
  push Not at h
  obtain ⟨i,hi,hbad⟩ := h
  obtain ⟨a,ha,hc⟩ := LiftReplay.worst_slice G hq R C 13 i
  let U := LiftReplay.slice G q R C 13 i a
  refine ⟨i+3*a,U,?_⟩
  constructor
  · omega
  · omega
  · exact LiftReplay.slice_subset ..
  · intro X hx
    rw [show i+3*a+3^14*X = LiftReplay.address 13 i a X by unfold LiftReplay.address; ring]
    exact (mem_filter.mp hx).2
  · have hh := lt_of_not_ge (mt scaled_real.mpr (not_le.mpr hbad))
    have hu : (bad G q (R+13) C i : ℝ) ≤ 3^13 * (U.card:ℝ) := by exact_mod_cast hc
    have he : 3^(q+(R+13)-1) = 3^13 * period q R := by
      unfold period
      rw [← pow_add,show 13+(q+R-1)=q+(R+13)-1 by omega]
    rw [he,Nat.cast_mul,mul_assoc] at hh
    have ht := hh.trans_le hu
    rw [Nat.cast_pow,Nat.cast_ofNat] at ht
    exact lt_of_mul_lt_mul_left ht (by positivity)

theorem cell_slice {k b : ℕ} (hk : 0 < k) (h : ¬ Summit.Cell G q k b d) :
    ∃ z U, Slice G (q+50) (13*(k-1)) (60*k+8*b) d z U := by
  apply fixed_slice (by omega)
  rwa [show 13*(k-1)+13=13*k by omega]

theorem width_bound (p : ℕ) :
    3^p * 2^30 ≤ 2^((317*p+199)/200 + 30) := by
  rw [pow_add]
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_iff_left (show (200:ℕ) ≠ 0 by decide)).mp
  rw [← pow_mul,mul_comm p,pow_mul,← pow_mul (2:ℕ)]
  exact (Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^200 ≤ 2^317) p).trans
    ((pow_mul 2 317 p).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

noncomputable def addresses (U : Finset ℕ) (P D : ℕ) :=
  U.image fun X => (2^D*X)%P

structure Aligned (U : Finset ℕ) (P d m e : ℕ) (L : Finset ℤ) : Prop where
  subset : L ⊆ Pass.lift (addresses U P (m+e)) P (2^m)
  lower : (1-((2:ℝ)^30)⁻¹) * 2^m * 2^(-(d:ℝ)/65536) ≤ L.card
  upper : (L.card : ℝ) ≤ 2^m * 2^(-(d:ℝ)/65536)

private theorem enough (hm : 60 ≤ m) (hd : d ≤ 30*65536) :
    (2:ℝ)^30 ≤ 2^m * 2^(-(d:ℝ)/65536) := by
  rw [← Real.rpow_natCast,← Real.rpow_natCast (2:ℝ) m,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hu : (60:ℝ) ≤ m := by exact_mod_cast hm
  have hv : (d:ℝ) ≤ 30*65536 := by exact_mod_cast hd
  norm_num
  linarith

private theorem trim {K : Finset ℤ} {u : ℝ} (hu : (2:ℝ)^30 ≤ u)
    (hK : (1-((2:ℝ)^30)⁻¹)*u ≤ K.card) :
    ∃ L ⊆ K, (1-((2:ℝ)^30)⁻¹)*u ≤ L.card ∧ (L.card:ℝ) ≤ u := by
  obtain ⟨L,hl,he⟩ := exists_subset_card_eq (min_le_left K.card ⌊u⌋₊)
  refine ⟨L,hl,?_⟩
  rw [he,Nat.cast_min]
  refine ⟨le_min hK ?_,(min_le_right ..).trans (Nat.floor_le (le_trans (by positivity) hu))⟩
  linarith only [Nat.lt_floor_add_one u,hu]

private theorem trim_floor {A : Finset ℕ} {P W : ℕ} {f : ℝ}
    (hp : 0 < P) (hW : P*2^30 ≤ W) (hA : A ⊆ range P)
    (hf : (P:ℝ)*f ≤ A.card) (hf' : 0 ≤ f) :
    (1-((2:ℝ)^30)⁻¹)*((W:ℝ)*f) ≤ (Pass.lift A P W).card := by
  have h₀ : (A.card:ℝ) * W ≤ (Pass.lift A P W).card * (P:ℝ) + A.card*(P:ℝ) := by
    exact_mod_cast Pass.lift_floor W hp hA
  have h₁ : (P:ℝ)*2^30 ≤ W := by exact_mod_cast hW
  have h₂ : 0 ≤ (W:ℝ)-P := by linarith only [h₁,Nat.cast_nonneg (α:=ℝ) P]
  have h₃ := mul_le_mul_of_nonneg_right hf h₂
  have h₄ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (Nat.cast_nonneg P) hf')
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<P)
  linarith only [h₀,h₃,h₄]

theorem Slice.align (h : Slice G q R C d z U)
    (hm : 60 ≤ m) (hd : d ≤ 30*65536) (hp : period q R * 2^30 ≤ 2^m) (e : ℕ) :
    ∃ L, Aligned U (period q R) d m e L := by
  let P := period q R
  have hp' : 0 < P := by unfold P period; positivity
  let A := addresses U P (m+e)
  have ha : A ⊆ range P := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hp')
  have hc : A.card = U.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact high_injective (m+e) (q+R-1) 0 (h.support hx) (h.support hy)
      (by simp only [zero_add]; exact he)
  have he : (P:ℝ) * 2^(-(d:ℝ)/65536) ≤ A.card := by rw [hc]; exact h.mass.le
  have hs := trim_floor hp' hp ha he (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hs
  obtain ⟨L,hl,lo,hi⟩ := trim (enough hm hd) hs
  exact ⟨L,hl,by rw [mul_assoc]; exact lo,hi⟩

variable {P : ℕ}

theorem Aligned.pos (h : Aligned U P d m e L) : L.Nonempty := by
  have hl := h.lower
  have hf : 0 < 1-((2:ℝ)^30)⁻¹ := by norm_num
  apply card_pos.mp
  apply (Nat.cast_pos (α:=ℝ)).mp
  exact lt_of_lt_of_le (by positivity) hl

theorem Aligned.entropy (h : Aligned U P d m e L) :
    (d:ℝ) / 65536 ≤ m - log (L.card:ℝ)/log 2 := by
  have hp : 0 < (L.card:ℝ) := by exact_mod_cast card_pos.mpr h.pos
  have hs := Real.log_le_log hp h.upper
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow (by norm_num)] at hs
  rw [le_sub_comm,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  linarith only [hs]

theorem Aligned.projection {u : ℤ} (h : Aligned U P d m e L) (hp : 0 < P) (hu : u ∈ L) :
    0 ≤ u ∧ u < (2:ℤ)^m ∧ ∃ X ∈ U, u ≡ (2:ℤ)^(m+e)*X [ZMOD P] := by
  obtain ⟨⟨hu₀,hu₁⟩,ha⟩ := Pass.lift_mem.mp (h.subset hu)
  obtain ⟨X,hX,he⟩ := mem_image.mp ha
  refine ⟨hu₀,by exact_mod_cast hu₁,X,hX,?_⟩
  have he' := congrArg (fun n : ℕ => (n:ℤ)) he
  rw [Pass.residue_int hp,Int.natCast_emod,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat] at he'
  exact he'.symm

#print axioms fixed_slice
#print axioms cell_slice
#print axioms width_bound
#print axioms Slice.align
#print axioms Aligned.entropy
#print axioms Aligned.projection

end CollatzLocal.Narrow.DensityRoute.Port.Opening
end
