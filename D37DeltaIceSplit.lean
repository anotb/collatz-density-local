module
public import D37LadderBids

/-!
# Two tolerances on one 340-trit population

The stricter offer uses the count tangent. Outside it the penalty for
failed lifts depends on whether the second offer still holds. Both
estimates spend the same total variance and error allowance.
-/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.IceSplit
open Finset _root_.CollatzLocal.Narrow.DensityRoute.Port.Seed
open Seed.Fluctuation.Slope (relaxed)

set_option maxHeartbeats 7000000
set_option maxRecDepth 17000
set_option exponentiation.threshold 12000

def CoarseResult (w p : ℕ) : Prop :=
  ∃ A : Finset ℕ, 3^(340-37)*p ≤ 1000000*A.card ∧
    ∀ y ∈ A, y < 3^340 ∧ y % 3^37 = Opening.address ∧
      Opening.toll (Calendar.Raised.Pass 0) 340 w y

/-- Clear the total cost by multiplying by 4 k w v 10^24.
All terms on both sides are nonnegative, without any assumption on
the order of the two quoted shares. -/
def room (s : Bid) (w p v q : ℕ) : Prop :=
  0 < w ∧ w ≤ v ∧ 0 < s.k ∧
  4*s.k*w*101611*10^8 + 8192*10^24 < 4*s.k*w*s.a + w*10^24 ∧
  4*s.k*w*v*(s.a*p*10^6+s.b*10^12+101611*10^20+s.k*133020^2+10^15) +
    (8192*(v*q+w*10^6)+w*v*p)*10^30 + 4*s.k*v*16384*10^15 ≤
  4*s.k*w*v*(14110677*10^18+101611*p*10^14) +
    (8192*(v*p+w*q)+w*v*10^6)*10^30

instance (s : Bid) (w p v q : ℕ) : Decidable (room s w p v q) := by
  unfold room
  infer_instance

noncomputable section

def margin (l : ℝ) (w : ℕ) := (8192/(w:ℝ)-1)/(4*l)

theorem prices {s : Bid} {w p v q : ℕ} (hs : room s w p v q) :
    0 < w ∧ w ≤ v ∧ 0 < s.penalty ∧
    101611/10000 + margin s.penalty w < s.slope ∧
    s.slope*((p:ℝ)/10^6)+s.offset+101611/10000*(1-(p:ℝ)/10^6)+
      margin s.penalty w*((q:ℝ)/10^6-(p:ℝ)/10^6)+
      margin s.penalty v*(1-(q:ℝ)/10^6)+
      s.penalty*relaxed.variance+8192/(w:ℝ)*relaxed.reserve ≤ relaxed.mean := by
  obtain ⟨hw,hwv,hk,ha,h⟩ := hs
  have hw' : (0:ℝ) < w := Nat.cast_pos.mpr hw
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr (hw.trans_le hwv)
  have hk' : (0:ℝ) < s.k := Nat.cast_pos.mpr hk
  refine ⟨hw,hwv,by unfold Bid.penalty; positivity,?_,?_⟩
  · have ha' : 4*(s.k:ℝ)*w*101611*10^8 + 8192*10^24 <
        4*(s.k:ℝ)*w*s.a + w*10^24 := by exact_mod_cast ha
    rw [margin,Bid.penalty,Bid.slope]
    field_simp
    linarith only [ha']
  have h' :
      4*(s.k:ℝ)*w*v*((s.a:ℝ)*p*10^6+(s.b:ℝ)*10^12+101611*10^20+(s.k:ℝ)*133020^2+10^15) +
        (8192*((v:ℝ)*q+(w:ℝ)*10^6)+(w:ℝ)*v*p)*10^30 + 4*(s.k:ℝ)*v*16384*10^15 ≤
      4*(s.k:ℝ)*w*v*(14110677*10^18+101611*(p:ℝ)*10^14) +
        (8192*((v:ℝ)*p+(w:ℝ)*q)+(w:ℝ)*v*10^6)*10^30 := by exact_mod_cast h
  unfold margin
  rw [Bid.penalty,Bid.slope,Bid.offset,Datum.variance,Datum.reserve,Datum.mean,
    show relaxed.sigma = 133020 by rfl,show relaxed.mass = 14110677 by rfl,
    show relaxed.error = 1 by rfl,Nat.cast_one,Nat.cast_ofNat,Nat.cast_ofNat]
  field_simp
  linarith only [h']

/-- With two nested sets the remaining price has coefficients
a - T - δ for the inner size and δ - δ' for the outer size. -/
theorem aggregate {S : Finset ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {f e r : ℕ → ℝ} {a b δ δ' T l J E V M p q : ℝ}
    (hj : 0 ≤ J) (hl : 0 < l) (ha : T+δ < a) (hd : δ' ≤ δ)
    (sub : ∀ i, P i → Q i)
    (he : ∀ i ∈ S, 0 ≤ e i) (hr : ∀ i ∈ S, 0 ≤ r i)
    (en : ∑ i ∈ S, e i ≤ S.card*V) (er : ∑ i ∈ S, r i ≤ S.card*E)
    (inside : ∀ i ∈ S, ¬P i → f i ≤ T+δ+l*e i+J*r i)
    (outside : ∀ i ∈ S, ¬Q i → f i ≤ T+δ'+l*e i+J*r i)
    (cap : ∑ i ∈ S.filter P, f i ≤ a*(S.filter P).card+b*S.card)
    (mean : S.card*M ≤ ∑ i ∈ S, f i)
    (price : a*p+b+T*(1-p)+δ*(q-p)+δ'*(1-q)+l*V+J*E ≤ M) :
    (S.card:ℝ)*p ≤ (S.filter P).card ∨ (S.card:ℝ)*q ≤ (S.filter Q).card := by
  have pt : ∀ i ∈ S, f i ≤ (if P i then f i-(T+δ) else 0) +
      (if Q i then δ-δ' else 0) + (T+δ') + l*e i + J*r i := by
    intro i hi
    by_cases hp : P i
    · rw [ite_eq_left hp,ite_eq_left (sub i hp)]
      linarith only [mul_nonneg hl.le (he i hi),mul_nonneg hj (hr i hi)]
    rw [ite_eq_right hp]
    by_cases hq : Q i
    · rw [ite_eq_left hq]
      linarith only [inside i hi hp]
    rw [ite_eq_right hq]
    simpa only [zero_add] using outside i hi hq
  have h := mean.trans (sum_le_sum pt)
  simp only [sum_add_distrib,← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  by_cases hq : (S.card:ℝ)*q ≤ (S.filter Q).card
  · exact Or.inr hq
  left
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  linarith only [h,cap,mul_le_mul_of_nonneg_left en hl.le,
    mul_le_mul_of_nonneg_left er hj,mul_le_mul_of_nonneg_left price (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_le_mul_of_nonneg_left (le_of_not_ge hq) (sub_nonneg.mpr hd)]

private theorem project {s : Bid} {w p v q : ℕ}
    (hs : room s w p v q) (hu : Upper relaxed s)
    (hm : (indices relaxed.q).card*relaxed.mean ≤ ∑ u ∈ indices relaxed.q, relaxed.avg u)
    (hv : Noise relaxed)
    (hfail : ∀ y : ℕ, ¬(Calendar.Raised.Pass 0) y → relaxed.F y ≤ 101611/10000) :
    CoarseResult w p ∨ CoarseResult v q := by
  classical
  let S := indices relaxed.q
  let ok (t i : ℕ) := Opening.toll (Calendar.Raised.Pass 0) relaxed.q t (site i)
  let J : ℝ := 8192/w
  obtain ⟨hw,hwv,hl,ha,hprice⟩ := prices hs
  have hw' : (0:ℝ) < w := Nat.cast_pos.mpr hw
  have hj0 : 0 ≤ J := by unfold J; positivity
  have hj (t : ℕ) (ht : w ≤ t) : 8192/(t:ℝ) ≤ J := by
    exact div_le_div_of_nonneg_left (by norm_num) hw' (Nat.cast_le.mpr ht)
  have h4 : 0 < (4:ℝ)*s.penalty := mul_pos (by norm_num) hl
  have hd : margin s.penalty v ≤ margin s.penalty w :=
    div_le_div_of_nonneg_right (sub_le_sub (hj v hwv) (le_refl (1:ℝ))) h4.le
  obtain ⟨X,R,e,r,he,her,h⟩ := hv
  have bad (t : ℕ) (ht : w ≤ t) :
      ∀ i ∈ S, ¬ok t i → relaxed.avg i ≤
        101611/10000+margin s.penalty t+s.penalty*e i+J*r i := by
    intro i hi hp
    let m := lifts relaxed.q
    let B := (range m).filter (fun u => ¬(Calendar.Raised.Pass 0) (site i+3^relaxed.q*u))
    have hbad : t*m < 8192*B.card := lt_of_not_ge hp
    have hn : 0 < B.card := by omega
    have hbad' : (t:ℝ)*m < 8192*B.card := by exact_mod_cast hbad
    have ht' : (0:ℝ) < t := Nat.cast_pos.mpr (hw.trans_le ht)
    have hJ : (m:ℝ) ≤ 8192/(t:ℝ)*B.card := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ht',mul_comm]
      exact hbad'.le
    have hδ : 8192/(t:ℝ)-1 ≤ 4*s.penalty*margin s.penalty t := by
      rw [margin,mul_div_cancel₀ _ h4.ne']
    obtain ⟨_,hr,hx,hx2,hr0,hpnt⟩ := h i hi
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right (hj t ht) hr) _)
    refine cell_bound (m:=m) (B:=B) (μ:=relaxed.avg i) (X:=X i) (R:=R i) (Nat.pow_pos (by decide : (0:ℕ)<3))
      (filter_subset _ _) hn hJ hl hδ hx hx2 (fun u hu => (hpnt u hu).1) hr0 ?_
    intro u hu
    obtain ⟨hu,fail⟩ := mem_filter.mp hu
    exact (hpnt u hu).2.trans (hfail _ fail)
  have sub (i : ℕ) (h : ok w i) : ok v i := h.trans (Nat.mul_le_mul_right _ hwv)
  have hc := aggregate (S:=S) (P:=ok w) (Q:=ok v) (e:=e) (r:=r)
    hj0 hl ha hd sub (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1) he her
    (bad w le_rfl) (bad v hwv) (hu _ (filter_subset _ _)) hm hprice
  have convertOffer (t n : ℕ) (hc : (S.card:ℝ)*((n:ℝ)/10^6) ≤ (S.filter (ok t)).card) :
      CoarseResult t n := by
    refine ⟨(S.filter (ok t)).image site,?_,?_⟩
    · rw [card_image_of_injective _ site_inj]
      rw [← mul_div_assoc,div_le_iff₀ (by norm_num),show (10:ℝ)^6 = 1000000 by norm_num,
        mul_comm _ (1000000:ℝ)] at hc
      have hnat : S.card*n ≤ 1000000*(S.filter (ok t)).card := by exact_mod_cast hc
      rw [show 340 = relaxed.q by rfl]
      simpa only [S,indices,card_range] using hnat
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have hy := site_mem (q:=relaxed.q) (by decide +kernel) hi
    exact ⟨hy.1,hy.2,hp⟩
  exact hc.imp (convertOffer w p) (convertOffer v q)

theorem eitherOffer {i w p v q : ℕ} (hw : Noise relaxed) (hi : i < 18)
    (hn : room (Ladder.tangent i) w p v q) : CoarseResult w p ∨ CoarseResult v q := by
  have hm := averaged_lower 20 (by decide) (by decide +kernel) (by decide +kernel)
    (Transport.opening_means 20 (Or.inl rfl))
  refine project hn (Ladder.upper i hi) ?_ hw ?_
  · rw [Ladder.unchanged.1,Ladder.unchanged.2.2,show relaxed.q = (datum 20).q by rfl]
    exact hm
  intro y hy
  rw [Ladder.unchanged.2.1,Datum.F]
  have ht : ((101611:ℝ)+(↑(0:ℕ)))/10000 = 101611/10000 := by rw [Nat.cast_zero,add_zero]
  exact le_of_not_ge fun hpass => hy (markRaised (u:=0) (datum 20) (by decide) (z:=y)
    (ht.le.trans hpass))

#print axioms prices
#print axioms aggregate
#print axioms eitherOffer
end
end CollatzLocal.Narrow.DensityRoute.Port.IceSplit
end
