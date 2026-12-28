module
public import D37SeedFeed
public import D37WsevenRaise

/-! A variable initial quote. The same failed-lift projection is used
with a new slope and count tangent for each chosen tolerance. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 6000

def Bid.room (s : Bid) (u : ℕ) (z : Datum) (w p : ℕ) : Prop :=
  0 < w ∧ 0 < s.k ∧ (101611+u)*10^8+s.d < s.a ∧
  8192*10^24 ≤ w*10^24+4*s.k*w*s.d ∧
  (w+16384)*z.error*10^15+w*((101611+u)*10^8+s.d+s.b)*10^12+w*s.a*p*10^6+w*s.k*z.sigma^2
    ≤ w*z.mass*10^18+w*((101611+u)*10^8+s.d)*p*10^6

instance (s : Bid) (u : ℕ) (z : Datum) (w p : ℕ) : Decidable (s.room u z w p) := by
  unfold Bid.room
  infer_instance

variable {u : ℕ}

theorem Bid.higher {s : Bid} {z : Datum} {w p : ℕ} (hs : s.room u z w p) :
    0 < w ∧ 0 < s.penalty ∧ (101611+(u:ℝ))/10000+s.extra < s.slope ∧
    8192/(w:ℝ)-1 ≤ 4*s.penalty*s.extra ∧
    ((101611+(u:ℝ))/10000+s.extra)*(1-(p:ℝ)/10^6)+s.slope*(p/10^6)+s.offset+
      s.penalty*z.variance+8192/(w:ℝ)*z.reserve ≤ z.mean := by
  obtain ⟨hw,hk,ha,hd,h⟩ := hs
  have hp : (0:ℝ) < w := Nat.cast_pos.mpr hw
  refine ⟨hw,by unfold penalty; positivity,?_,?_,?_⟩
  · have ha' : (101611+(u:ℝ))*10^8+s.d < s.a := by exact_mod_cast ha
    rw [extra,slope]
    linarith only [ha']
  · have hd' : (8192:ℝ)*10^24 ≤ (w:ℝ)*10^24+4*(s.k:ℝ)*w*s.d := by exact_mod_cast hd
    rw [penalty,extra]
    field_simp
    linarith only [hd']
  have h' : ((w:ℝ)+16384)*z.error*10^15+w*((101611+(u:ℝ))*10^8+(s.d:ℝ)+s.b)*10^12+
      w*(s.a:ℝ)*p*10^6+w*(s.k:ℝ)*(z.sigma:ℝ)^2 ≤
      w*(z.mass:ℝ)*10^18+w*((101611+(u:ℝ))*10^8+(s.d:ℝ))*p*10^6 := by exact_mod_cast h
  rw [extra,slope,offset,penalty,Datum.variance,Datum.reserve,Datum.mean]
  field_simp
  linarith only [h']

theorem projectRaised {z : Datum} {w p : ℕ} {s : Bid} (hq : 37 ≤ z.q)
    (hs : s.room u z w p) (hu : Upper z s)
    (hm : (indices z.q).card*z.mean ≤ ∑ u ∈ indices z.q, z.avg u)
    (hv : Noise z) (hfail0 : ∀ y : ℕ, ¬(Calendar.Raised.Pass u) y → z.F y ≤ (101611+(u:ℝ))/10000) :
    ∃ A : Finset ℕ, 3^(z.q-37)*p ≤ 1000000*A.card ∧
      ∀ y ∈ A, y < 3^z.q ∧ y % 3^37 = Opening.address ∧ Opening.toll (Calendar.Raised.Pass u) z.q w y := by
  classical
  let S := indices z.q
  let P (i : ℕ) := Opening.toll (Calendar.Raised.Pass u) z.q w (site i)
  let J : ℝ := 8192/w
  obtain ⟨hw,hl,ha,hd,hprice⟩ := s.higher hs
  have hw' : (0:ℝ) < w := Nat.cast_pos.mpr hw
  have hj0 : 0 ≤ J := by unfold J; positivity
  obtain ⟨X,R,e,r,he,her,h⟩ := hv
  have bad : ∀ i ∈ S, ¬P i → z.avg i ≤ (101611+(u:ℝ))/10000+s.extra+s.penalty*e i+J*r i := by
    intro i hi hp
    let m := lifts z.q
    let B := (range m).filter (fun v => ¬(Calendar.Raised.Pass u) (site i+3^z.q*v))
    have hbad : w*m < 8192*B.card := lt_of_not_ge hp
    have hn : 0 < B.card := by omega
    have hbad' : (w:ℝ)*m < 8192*B.card := by exact_mod_cast hbad
    have hJ : (m:ℝ) ≤ J*B.card := by
      rw [show J = 8192/(w:ℝ) from rfl,div_mul_eq_mul_div, le_div_iff₀ hw',mul_comm]
      exact hbad'.le
    obtain ⟨_,_,hx,hx2,hr0,hpnt⟩ := h i hi
    refine cell_bound (m:=m) (B:=B) (μ:=z.avg i) (X:=X i) (R:=R i) (by unfold m lifts; positivity)
      (filter_subset _ _) hn hJ hl hd hx hx2 (fun v hv => (hpnt v hv).1) hr0 ?_
    intro v hv
    obtain ⟨hv,hfail⟩ := mem_filter.mp hv
    exact (hpnt v hv).2.trans (hfail0 _ hfail)
  have hc := coarse_bound (S:=S) (P:=P) (e:=e) (r:=r)
    hj0 hl ha (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1) he her bad
    (hu _ (filter_subset _ _)) hm hprice
  refine ⟨(S.filter P).image site,?_,?_⟩
  · rw [card_image_of_injective _ site_inj]
    rw [← mul_div_assoc,div_le_iff₀ (by norm_num),show (10:ℝ)^6 = 1000000 by norm_num,
      mul_comm _ (1000000:ℝ)] at hc
    have hnat : S.card*p ≤ 1000000*(S.filter P).card := by exact_mod_cast hc
    simpa only [S,indices,card_range] using hnat
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact ⟨(site_mem hq hi).1,(site_mem hq hi).2,hp⟩


theorem markRaised (d : Datum) (hr : d.h ≤ 2665) {z : ℕ}
    (hs : (101611+(u:ℝ))/10000 ≤ d.F z) :
    Calendar.Raised.Pass u z := by
  apply Calendar.Raised.pass_of_mean (family_eligible (L:=d.lo) (U:=d.hi)
    d.origin_ok.1 d.origin_ok.2 hr)
  have div8 {v t : ℝ} (h : t ≤ 1/8*v) : t ≤ v/8 := by linarith only [h]
  apply div8
  exact hs

#print axioms Bid.higher
#print axioms projectRaised
#print axioms markRaised
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end
