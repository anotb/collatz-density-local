module
public import D37StageShiftProof
public import D37DeltaWeightGrid

/-! The conditional estimates telescope against the original tail weights. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Weight
open Finset Encodable Heat
open Decode (State Move moves Path)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {P : Decode.Prices} {Y : Increment} {A : Potential}
  {p : Config} {q : State} {d x : ℚ} {t : ℝ}

theorem peak (R : One P Y) (hp : P.Checked) (hs : selected p)
    (i : ℕ) (hi : i < (Guard.grid p).length) (q : State) (hq : q.ok) :
    (10:ℚ)^10 * value P Y q (p.J-2) 0 (target p i) ≤ price p i := by
  obtain ⟨b,z,h⟩ := all_rows p hs i hi
  obtain ⟨H,hv,he⟩ := pay h
  have c := R.control H hv hp hq (p.J-2) 0 (by norm_num : (0:ℝ) ≤ 0)
  rw [Rat.cast_zero] at c
  have e := c.trans (add_le_add (le_refl _)
    (charge_mono H le_rfl (upper_nonneg _) le_rfl (R.hi _ hq).2 le_rfl))
  have hb := (mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 10^10 by norm_num)).trans he
  exact_mod_cast hb

theorem late_price (R : One P Y) (h : Centering P A Y) (hc : P.Checked) (hp : selected p)
    (q : State) (v : Path) (hq : q.ok) (hv : v ∈ P.all q 2)
    (hi : idx A q v < (Guard.grid p).length) :
    (10:ℚ)^10 * (∑ w ∈ P.all q p.J with w.take 2 = v ∧ Exceeds A p q w, P.invProb q w) ≤
      P.invProb q v * (price p (idx A q v) : ℚ) := by
  have hv' := State.finish_ok ((P.mem_all hq _ _).mp hv).2.1
  let S := (P.all q p.J).filter fun w => w.take 2 = v ∧ Exceeds A p q w
  let T := (P.all (q.finish v) (p.J-2)).filter
    (Hit Y (q.finish v) (p.J-2) 0 (target p (idx A q v)))
  let f : Path → Path := fun w => w.drop 2
  have e : ∀ w ∈ S, v ++ f w = w := by
    intro w hw
    rw [← (mem_filter.mp hw).2.1,show f w=w.drop 2 from rfl,List.take_append_drop]
  have inj : Set.InjOn f (S : Set Path) := by
    intro a ha b hb eq
    exact (e a ha).symm.trans ((congrArg (List.append v) eq).trans (e b hb))
  have sub : S.image f ⊆ T := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    obtain ⟨hw,he,hx⟩ := mem_filter.mp hw
    exact mem_filter.mpr (h.rest hp hq hw he hx)
  have le : (∑ w ∈ S, P.invProb q w) ≤ P.invProb q v *
      value P Y (q.finish v) (p.J-2) 0 (target p (idx A q v)) := by
    calc
      _ = ∑ w ∈ S.image f, P.invProb q (v++w) := by
        rw [sum_image inj]
        exact sum_congr rfl fun w hw => congrArg (P.invProb q) (e _ hw).symm
      _ = P.invProb q v * ∑ w ∈ S.image f, P.invProb (q.finish v) w := by
        simp only [Decode.Prices.inv_append,mul_sum]
      _ ≤ P.invProb q v * ∑ w ∈ T, P.invProb (q.finish v) w := by
        apply mul_le_mul_of_nonneg_left _ (P.inv_nonneg _ _)
        exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => P.inv_nonneg _ _)
      _ = _ := by simp only [T,sum_filter,value,mul_ite,mul_one,mul_zero]
  refine (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℚ) ≤ 10^10)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (peak R hc hp _ hi _ hv') (P.inv_nonneg _ _)


section Costs
variable {g : Tables p} {x : ℕ} {d : Batch} {B : Finset ℕ}

theorem slot_price (hp : selected p) (hc : Centering g.P A Y) (R : One g.P Y)
    (hd : Allocation g x d) (h : Measured A g x d)
    (j : ℕ) (hj : j ∈ slots g d) :
    (10:ℚ)^10 * (∑ e ∈ (d.deck g x ∅).all with slot e=j, (d.deck g x ∅).overflow e) ≤
      (classes A g x d).mu j * (price p ((classes A g x d).key j):ℚ) := by
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  simp only [classes,unpair_encode]
  refine le_trans (le_of_eq (congrArg (fun z : ℚ => (10:ℚ)^10 * z)
    (slot_sum (d.deck g x ∅) (show i ∈ (d.deck g x ∅).starts from hi) v))) ?_
  let l := d.book i
  change (10:ℚ)^10 * (l.rate g x * charged g l v) ≤
    masses g x l v * (price p (idx A l.q v) : ℚ)
  by_cases ht : Decode.broke l.q l.θ v = 0
  · have hz := late_price R hc g.checked hp _ _ (hd.good _ hi).ok hv (h.indexBound i hi v hv ht)
    have he := mul_le_mul_of_nonneg_left
      (charged_bound A hp (hd.good _ hi) (h.caps _ hi) v) (by positivity : (0:ℚ) ≤ 10^10)
    rw [masses,ite_eq_left ht,mul_assoc (l.rate g x),mul_left_comm ((10:ℚ)^10)]
    exact mul_le_mul_of_nonneg_left (he.trans hz) (hd.good _ hi).weight
  · rw [masses,ite_eq_right ht,charged_zero hp (hd.good _ hi) (h.caps _ hi) ht]
    simp

theorem clock_price (hp : selected p) (hc : Centering g.P A Y) (R : One g.P Y)
    (hd : Allocation g x d) (h : Measured A g x d) (B : Finset ℕ) :
    (d.deck g x B).sample.family.clock ≤ premium p := by
  let c := classes A g x d
  let E := d.deck g x ∅
  have cover : ∀ e ∈ E.all, slot e ∈ slots g d := by
    intro e he
    obtain ⟨hi,hw⟩ := Deck.all_mem.mp he
    refine mem_biUnion.mpr ⟨e.1,hi,?_⟩
    exact mem_image.mpr ⟨e.2.take 2,first_two (hd.good _ hi).ok hp hw,rfl⟩
  have hc' : (10:ℚ)^10 * (∑ e ∈ E.all, E.overflow e) ≤
      ∑ j ∈ slots g d, c.mu j * (price p (c.key j) : ℚ) := by
    rw [← sum_fiberwise_of_maps_to cover,mul_sum]
    exact sum_le_sum (slot_price hp hc R hd h)
  have hb := (Guard.sum_le_bill (retain h.tails)).trans (check hp)
  rw [Deck.overflow_eq]
  change (∑ e ∈ E.all, E.overflow e) ≤ _
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 10^10 by norm_num)
  exact hc'.trans (le_of_mul_le_mul_left hb (by norm_num))

#print axioms peak
#print axioms clock_price
end Costs
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Weight
end
