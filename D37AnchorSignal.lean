module
public import D37AnchorBinomial
public import D37AnchorProfile
public import D37NoiseLateLaw

/-! All eight opening clocks at a fixed tested conductor. -/
@[expose] public section
namespace CollatzLocal.Narrow.Anchor
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five
open DensityRoute.Port DensityRoute.Port.Seed.Fluctuation
open _root_.CollatzLocal.AnchorRaw
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 56000
set_option exponentiation.threshold 6000
attribute [local irreducible] Hulls.column wave AnchorRaw.cumulative AnchorRaw.maxima AnchorRaw.slow
variable {r s a i : ℕ} {x : ResidueGroup s}

private theorem round (b p : ℕ) :
    2*((b:ℝ)/S)*((p:ℝ)/S) ≤ ((1+2*b*p/S:ℕ):ℝ)/S := by
  have hp := scale_pos
  have hh : 2*b*p ≤ (1+2*b*p/S)*S := by
    rw [Nat.add_comm 1]
    exact ((Nat.div_lt_iff_lt_mul (by decide +kernel : 0 < S)).mp (Nat.lt_succ_self _)).le
  have he : (2:ℝ)*b*p ≤ ((1+2*b*p/S:ℕ):ℝ)*S := by exact_mod_cast hh
  field_simp
  rw [mul_comm (S:ℝ)]
  exact he

theorem sign_bound (hc : ArcCover) (hr : r < 7) (hs : s ≤ 800)
    (hx : IsUnit x) (k : Fin 8) (b : ℕ) :
    ‖signed x (dates k.val-AnchorRaw.heads r) b‖ ≤
      (AnchorRaw.sign s b (prob r k.val b):ℝ)/S := by
  let p := prob r k.val b
  have h := signed_edge (residual hs hx b) (basic_bound hs _ hx) (dates k.val-AnchorRaw.heads r)
  have he : ‖signed x (dates k.val-AnchorRaw.heads r) b‖ ≤ (AnchorRaw.edge s b p:ℝ)/S := by
    unfold AnchorRaw.edge
    rw [Nat.cast_add,add_div]
    refine h.trans (add_le_add le_rfl ?_)
    have hp := scale_pos
    exact (mul_le_mul_of_nonneg_left (fair_small hr k b)
      (by positivity : (0:ℝ) ≤ 2*((basic (s-b):ℝ)/S))).trans (round _ _)
  unfold AnchorRaw.sign
  rcases min_choice (AnchorRaw.top s b) (AnchorRaw.edge s b (prob r k.val b)) with h'|h'
  · rw [h']
    exact sign_top hc hs hx b _
  rw [h']
  exact he

theorem column_bound (hc : ArcCover) (hr : r < 7) (ha : a ≤ 1560) (hs : a-i ≤ 800)
    (z : Z) (hz : IsUnit z) (k : Fin 8) :
    ‖Hulls.column (AnchorRaw.heads r) a z i k‖ ≤ (AnchorRaw.part r i a k:ℝ)/(2*S) := by
  have hh := (schedule_ok r hr).2.2.2.2.1
  let u := lows k.val-i
  let v := lows k.val+90-i
  let p := prob r k.val u
  let q := prob r k.val v
  let f := ‖Hulls.column (AnchorRaw.heads r) a z i k‖
  have hm : f ≤ ((2*(q+1-p):ℕ):ℝ)/(2*S) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (Hulls.column_cap (AnchorRaw.heads r) a z i k).trans (mass_bound hr i k)
  change f ≤ ((if a ≤ i ∨ p=q then 2*(q+1-p) else min (2*(q+1-p))
    (AnchorRaw.sign (a-i) u p + AnchorRaw.sign (a-i) v q):ℕ):ℝ)/(2*S)
  split
  · exact hm
  next h =>
    rcases min_choice (2*(q+1-p)) (AnchorRaw.sign (a-i) u p + AnchorRaw.sign (a-i) v q) with h'|h'
    · rwa [h']
    rw [h',Nat.cast_add,mul_comm (2:ℝ),← div_div,add_div]
    obtain ⟨y,hy,he⟩ := Hulls.column_pulse (k:=k) (by omega : i < a) ha z hz
      (hh.trans (first_range k).1)
    rw [← (clocks_ok k).1,← (clocks_ok k).2] at he
    unfold f
    rw [he]
    exact (difference_le y (dates k.val-AnchorRaw.heads r) u v).trans (div_le_div_of_nonneg_right
      (add_le_add (sign_bound hc hr hs hy k u) (sign_bound hc hr hs hy k v)) (by norm_num))

theorem total_eq (r i a : ℕ) :
    (AnchorRaw.total r i a:ℝ) = ∑ k : Fin 8, (AnchorRaw.part r i a k.val:ℝ) := by
  rw [Fin.sum_univ_eight,AnchorRaw.total]
  simp only [Nat.cast_add]
  rfl

def Verifies (r : ℕ) : Prop := ∀ i < 1392, AnchorRaw.heads r ≤ i+1461 → checkAt r i

theorem joint_bound (hc : ArcCover) (hr : r < 7) (ha : a ≤ 1560) (hs : a-i ≤ 800)
    (z : Z) (hz : IsUnit z) :
    ‖Hulls.joint (AnchorRaw.heads r) a z i‖ ≤ (AnchorRaw.total r i a:ℝ)/(16*10^10) := by
  have h := Tail.mean_eight (Hulls.column (AnchorRaw.heads r) a z i)
    (fun k => (AnchorRaw.part r i a k.val:ℝ)/(2*S)) (column_bound hc hr ha hs z hz)
  rw [← sum_div,← total_eq] at h
  refine le_trans h ?_
  unfold S
  push_cast
  exact le_of_eq (by ring)

theorem signal (hc : ArcCover) (hr : r < 7) (hv : Verifies r)
    (hl : mesh (65+r) < a) (hu : a ≤ mesh (65+r+1))
    {ξ : ResidueGroup a} (hξ : IsUnit ξ) (hi : i < 1392) :
    ‖wave (616+stop (65+r+1)) ξ i‖ ≤ (peak r i:ℝ)/(16*10^10) := by
  obtain ⟨hm,hn,hw,he,ht,hj,_⟩ := schedule_ok r hr
  have hh : 65+r < steps := by unfold steps; omega
  obtain ⟨_,_,hh',_⟩ := schedule.2.2 _ hh
  rw [← he]
  by_cases h : AnchorRaw.heads r ≤ i+1461
  · have hb : a-i ≤ 800 := by omega
    have hp : AnchorRaw.total r i a ≤ peak r i := by
      have hh₁ := hv i hi h (a-(lefts r+1)) (by omega)
      rwa [Nat.add_sub_of_le (by omega : lefts r+1 ≤ a)] at hh₁
    obtain ⟨z,hz,eq⟩ := Hulls.move_unit (by omega : 0 < a) (hu.trans hh') hξ (AnchorRaw.heads r)
    have h1 := joint_bound hc hr (hu.trans hh') hb z hz
    have h2 := congrArg (fun g : ℕ → ℂ => ‖g i‖) eq
    exact h2.trans_le (h1.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity)))
  rw [Hulls.zero_wave ht (by omega),norm_zero]
  positivity

#print axioms sign_bound
#print axioms column_bound
#print axioms signal
end
end CollatzLocal.Narrow.Anchor
end
