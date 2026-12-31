module
public import D37DeltaBloomBudSum
public import D37DeltaBloomBudRun
public import D37DeltaWinterCorrection

/-! The last 64 bits and the lower bits share the same failing slice. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bud
open Finset Real
open Opening (Slice Aligned period)
open Pass (State)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {G U : Finset ℕ} {k b d g z m e : ℕ} {L : Finset ℤ}

theorem aligned_small {P : ℕ} (ha : Opening.Aligned U P d m e L)
    (hD : d ≤ 1966080) : (2:ℝ)^m ≤ 2^34 * L.card := by
  have hd : (d : ℝ) ≤ 1966080 := by exact_mod_cast hD
  have hv : ((2:ℝ)^30)⁻¹ ≤ 2^(-(d:ℝ)/65536) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hx := mul_le_mul_of_nonneg_left hv
    (mul_nonneg (show (0:ℝ) ≤ 1-((2:ℝ)^30)⁻¹ by norm_num)
      (show (0:ℝ) ≤ 2^m by positivity))
  linarith only [hx,ha.lower,show (0:ℝ) ≤ 2^m by positivity]

theorem aligned_rem {P : ℕ} (ha : Opening.Aligned U P d m e L) (hp : 0 < P)
    (x : ℤ) (hx : x ∈ L) : Pass.rem m x = x := by
  obtain ⟨hl,hu,_⟩ := ha.projection hp hx
  exact Int.emod_eq_of_lt hl hu

theorem Chain.Good.bound {a : Chain}
    (ok : Chain.Good (Summit.Cell G 340) k b g a)
    (s : Slice G (340+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Aligned U (period (340+50) (13*(k-1))) d m e L)
    (hm : m = localWidth k) (hw : m ≤ 3500) (he : e ≤ 57) (hk : 0 < k) :
    value m L a ≤ Chain.price d a := by
  obtain ⟨E,H,hs,ht⟩ := run_packets s ha hm hw he hk hm.ge ok.sep ok.each
  have eq : boundary m e a.ps = m - top a.ps ∧ phase z a.ps = 1 := by
    have ne := ok.ne
    cases h : a.ps with
    | nil => exact False.elim (ne h)
    | cons => exact ⟨rfl,rfl⟩
  rw [eq.1,eq.2] at hs
  have cnt := packet_size s ha hm ((top_le ok.sep).trans hm.ge) he ok.clock
    ok.pos ok.rank ok.prior hs
  have hl := ha.pos
  have hc := (Cove.Trip.bound Cove.local_center hl (le_refl (0:ℝ)) ht).1
  have hn : E.Nonempty := by
    obtain ⟨u,hu⟩ := hl
    obtain ⟨v,hv,_⟩ := mem_image.mp (hc (mem_image_of_mem _ hu))
    exact ⟨v,hv⟩
  have hL : (0:ℝ) < L.card := by exact_mod_cast card_pos.mpr ha.pos
  have hE : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr hn
  have le := Real.log_le_log hE cnt
  unfold factor at le
  rw [log_mul (by positivity) hL.ne', log_rpow (by norm_num)] at le
  have ld : (log (E.card:ℝ)-log (L.card:ℝ)) / log 2 ≤ ((d:ℝ)-a.old+1)/65536 := by
    rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
    linarith only [le]
  have total := Cove.passage ha.pos (le_refl (0:ℝ)) ht
  rw [add_zero] at total
  unfold value Chain.price
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact total.trans (add_le_add_left ld _)

theorem total_spend {x y : ℕ} {cs : List Chain}
    (h : Good (Summit.Cell G 340) k b d g x y cs)
    (s : Slice G (340+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Aligned U (period (340+50) (13*(k-1))) d m e L)
    (hm : m = localWidth k) (hw : m ≤ 3500) (he : e ≤ 57) :
    ∑ i ∈ Ico 0 (m-64), Pass.raised L 0 i <
      ((d:ℝ)-upperCost (high d x y))/65536 := by
  have hh : (cs.map (value m L)).sum ≤ (cs.map (Chain.price d)).sum := by
    have imp : ∀ a ∈ cs, value m L a ≤ Chain.price d a :=
      fun a ha' => (h.each a ha').bound s ha hm hw he h.pos
    clear h
    induction cs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (imp _ (by simp)) (ih (fun i hi => imp i (List.mem_cons_of_mem _ hi)))
  have hx := (sum_bound h ha.pos hm).trans hh
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.below
  exact lt_of_mul_lt_mul_left (hx.trans_lt h.price) (by positivity)

theorem law (G : Finset ℕ) : Law (Summit.Cell G 340) := by
  intro k b d g x y cs h
  by_contra hx
  obtain ⟨z,U,s⟩ := Opening.cell_slice h.pos hx
  obtain ⟨e,he,front⟩ := Pass.high64CoarseCoarse (j:=(2*x+2*y)/4) s h.pos h.time h.upper h.correction (by omega)
  obtain ⟨hm,hp⟩ := width_ok k
  have hw : localWidth k ≤ 3500 := by have := h.limit; unfold localWidth; omega
  obtain ⟨L,ha⟩ := s.align (by omega) h.dhi hp e
  have hrem := aligned_rem ha (by unfold period; positivity)
  have hhigh := high_bound (x:=x) (y:=y) (d:=d) hm ha.pos hrem (aligned_small ha h.dhi)
    (front _ _ ha hm hp)
  have hlow := total_spend h s ha rfl hw he
  have ht := Pass.raised_total ha.pos (by omega : 0 < localWidth k) 0
  rw [← sum_Ico_consecutive (Pass.raised L 0) (by omega : 0 ≤ localWidth k - 64) (by omega : localWidth k - 64 ≤ localWidth k)] at ht
  linarith only [ht,hhigh,hlow,ha.entropy]

#print axioms Chain.Good.bound
#print axioms total_spend
#print axioms law
end CollatzLocal.Narrow.DensityRoute.Port.Bud
end
end
