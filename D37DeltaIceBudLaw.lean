module
public import D37DeltaIceBudForm
public import D37DeltaIceLedger
public import D37DeltaBloomBudLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the 51-bit moving row, two corrections and the earlier
packet deadlines to certify the 340-trit row. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.IceBud
open Bud
open Finset Real
open Graph (R)
open IceLine
open Opening (Slice Aligned period)
open Pass (State)
open BloomMasks (supported rank clearance masks reserve Angle)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {G U : Finset ℕ} {k b d d' g z m e : ℕ}
  {L C : Finset ℤ} {A : ℤ → ℤ} {ps : List Packet}

theorem speed {r h : ℕ} (s : Slice G (340+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Aligned U (period (340+50) (13*(k-1))) d m e L)
    (hm : m = localWidth k) (hh : h ≤ m) (he : e ≤ 44)
    (hb : earlier h r ≤ b) (hr : 0 < r) (hr' : r ≤ k)
    (hp : Summit.Cell G 340 (k-r) (b-earlier h r) d')
    (hs : State L C z m e (13*r) (m-h) 1 A) :
    (C.card:ℝ) ≤ factor d d'*L.card := by
  obtain ⟨hm',hper⟩ := width_ok k
  rw [← hm] at hm' hper
  have rel : (60*(k-r) + 8*(b-earlier h r)) + (h+e) ≤ 60*k + 8*b := by
    unfold earlier at *
    omega
  apply ha.ratio (d':=d') (j:=20) hper (by omega) le_rfl
  apply s.packet_count (C':=60*(k-r)+8*(b-earlier h r)) (R':=13*(k-r)) (a:=m-h) (D:=h+e) (y:=1)
    (r:=13*r) (H:=fun i => A i) (c:=-(2:ℤ)^(m-20)) ha (by decide) (by omega)
    (by omega) (by omega) rel (.inl rfl) hp
  · intro u hu
    obtain ⟨hl,hu'⟩ := (hs.2 u hu).1.box (by omega)
    push_cast
    exact ⟨hl,by linarith⟩
  · exact fun _ hu => hs.shifted hu (by omega)

theorem execute {w : ℕ}
    (s : Slice G (340+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Opening.Aligned U (period (340+50) (13*(k-1))) d m e L)
    (hm : m = localWidth k) (hw : m ≤ 3500) (he : e ≤ 44) (_hk : 0 < k)
    (lim : w ≤ m) (sep : separated w ps)
    (ready : ∀ p ∈ ps, FitsPacket (Summit.Cell G 340) k b g p) :
    ∃ (E : Finset ℤ) (A' : ℤ → ℤ),
      State L E z m e (13 * ranks ps) (boundary m e ps) (phase z ps) A' ∧
      Cove.Trip L m (fun p : Packet => m-p.h) (fun p => m-p.f)
        (fun p => (p.s.g:ℝ)/1024) (charge d)
        ps (m-top ps) E := by
  have h0 : State L L z m e 0 (m+e) z (fun _ => 0) :=
    State.init z m e fun _ h => (Pass.lift_mem.mp (ha.subset h)).1.imp_right (by
      rw [Nat.cast_pow,Nat.cast_ofNat]; exact id)
  induction ps generalizing w with
  | nil =>
    refine ⟨L,fun _ => 0,?_,?_⟩
    · simpa [boundary,phase,ranks] using h0
    · simpa [top] using (Cove.Trip.nil (L:=L) (m:=m) (a:=fun p : Packet => m-p.h)
        (b:=fun p => m-p.f) (γ:=fun p => (p.s.g:ℝ)/1024)
        (fee:=charge d))
  | cons p ps ih =>
    obtain ⟨hfit,hclr,sep⟩ := sep
    have head := ready p (by simp)
    have hlen := head.len
    obtain ⟨C,A,hs,trip⟩ := ih (w:=p.f-clearance p.v) (by omega) sep
      (fun i hi => ready i (List.mem_cons_of_mem _ hi))
    have hh := top_le sep
    have hlow : 20 ≤ m := by have := (width_ok k).1; omega
    have hphase : ¬3 ∣ phase z ps := by
      cases ps with
      | nil => exact s.unit
      | cons => exact (by decide : ¬3 ∣ (1:ℕ))
    let t := boundary m e ps
    have htime : m-top ps ≤ t := by cases ps <;> simp [t,boundary,top]
    have gap : m-p.h + (p.h-p.f) + clearance p.v ≤ min m t := by omega
    have room := head.room
    have gap0 : m-p.h + (p.h-p.f) + clearance p.w ≤ min m (m+e) := by omega
    have hp : 0 < p.h-p.f := by omega
    obtain ⟨E,A',hst,hmove⟩ := movement hs hphase hlow hw gap head.mobile hp head.angle
    obtain ⟨B,A'',hsolo,hsingle⟩ := movement h0 s.unit hlow hw gap0 head.alone hp head.angle'
    rw [zero_add] at hsolo
    have hc := speed (r:=rank p.w) (C:=B) (A:=A'') s ha hm (by omega : p.h ≤ m) he head.clock
      (reserve head.alone).2.2.2 head.solo head.prior (by simpa using hsolo)
    have heq : m-p.h+(p.h-p.f)=m-p.f := by omega
    rw [heq] at hmove hsingle
    have hcv := Slope29.Slope.curve head.ready head.fits
    refine ⟨E,A',?_,?_⟩
    · simpa only [boundary,phase,ranks,Nat.mul_add] using hst
    · refine Cove.Trip.cons (j:=p) (R:=factor d p.old) (β:=(p.s.p:ℝ)/2^24) trip
        (by omega) (by omega) ?_ hmove hsingle hc le_rfl
      rwa [show m-p.f-(m-p.h)=p.h-p.f by omega]

private theorem bound_sum {α : Type} (f : α → ℝ) (g : α → ℕ) (l : List α)
    (h : ∀ a, 1024*(R:ℝ)*65536 * f a ≤ (g a:ℝ)) :
    1024*(R:ℝ)*65536 * (l.map f).sum ≤ ((l.map g).sum:ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Nat.cast_add]
    exact add_le_add (h a) ih

theorem Good51.price {P : ℕ → ℕ → ℕ → Prop} {k b d g x y : ℕ} {cs : List Chain}
    (h : Good51 P k b d g x y cs) :
    (cs.map (Chain.price d)).sum <
      ((g:ℝ)/1024) * (((d:ℝ) - frontCost (need d x y))/65536) := by
  have he : frontCost (need d x y) ≤ d := by
    by_contra q
    have a := h.bill
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge q),Nat.mul_zero] at a
    exact Nat.not_lt_zero _ a
  have hu := (Nat.cast_lt (α:=ℝ)).mpr h.bill
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub he] at hu
  have hz := lt_of_le_of_lt (bound_sum _ _ _ (Chain.price_le d)) hu
  have posR : (0:ℝ) < R := by norm_num [R]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1024*(R:ℝ)*65536 by positivity)
  linarith only [hz]

theorem highBound51 {x y d m : ℕ} {L : Finset ℤ} (hm : 64 ≤ m)
    (hL : L.Nonempty) (hl : ∀ z ∈ L, Pass.rem m z = z)
    (ht : (2:ℝ)^m ≤ 2^34 * (L.card : ℝ))
    (factor : ∃ W : ℕ → ℝ, (∀ k : ℕ, k ≤ 2^64 → (k:ℝ) ≤ W k) ∧
      (∀ k : ℕ, 0 < k → k ≤ 2^64 →
        Gauss.shift (679/512) ((k:ℝ)/2^64) ≤ ((k:ℝ)/2^64) * (W k/k)^3) ∧
      (∑ u ∈ L.image (Pass.rem (m-64)), Pass.cost L (m-64) m m W u) ≤
        2^(((d:ℝ)-((2*x+y)/3 : ℕ)+1)/65536)*L.card) :
    65536 * (∑ i ∈ Ico (m-64) m, Pass.raised L 0 i) ≤ (frontCost (need d x y) : ℝ) := by
  obtain ⟨W, hw, he, hz⟩ := factor
  have aux (line : Graph.Line) (line_ok : line.ok = true)
      (hc : line.c = 679) (hr : line.r = 3) :
      65536 * (∑ i ∈ Ico (m-64) m, Pass.raised L 0 i) ≤ (line.cost (need d x y) : ℝ) := by
    refine Normal.ordinary_lift line_ok hL (Nat.sub_le ..) le_rfl hl ht
      (R:=growth d ((2*x+y)/3)) ?_ ?_ ?_ hz
    · exact growth_price ..
    · rw [show m-(m-64) = 64 by omega]
      exact hw
    · rw [show m-(m-64) = 64 by omega,hc,
        hr,Nat.cast_ofNat]
      exact he
  simp only [frontCost,Nat.cast_min,le_min_iff]
  exact ⟨aux arc0 arc0_ok rfl rfl, aux arc1 arc1_ok rfl rfl,
    aux arc2 arc2_ok rfl rfl, aux arc3 arc3_ok rfl rfl, aux arc4 arc4_ok rfl rfl⟩

theorem sumBound51 {P : ℕ → ℕ → ℕ → Prop} {x y : ℕ} {cs : List Chain}
    (hk : Good51 P k b d g x y cs)
    (hL : L.Nonempty) (hm : m = localWidth k) :
    (g:ℝ)/1024 *
      (∑ i ∈ Ico 0 (m-64), Pass.raised L 0 i) ≤ (cs.map (value m L)).sum := by
  have hf := distribute cs m (fun i => Pass.raised L 0 i / 1024)
    (value m L) (fun a i => a.hit m i) value_eq
  rw [hf,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=Ico 0 (m-64)) ?_ ?_)
  · refine sum_le_sum (fun i hi => ?_)
    have he := hk.cover i (by rw [←hm];exact (mem_Ico.mp hi).2)
    rw [← hm] at he
    have hv := Pass.raised_nonneg hL (le_refl (0:ℝ)) i
    have hg := (Nat.cast_le (α:=ℝ)).mpr he
    refine le_trans ?_
      (mul_le_mul_of_nonneg_right hg (div_nonneg hv (by norm_num : (0:ℝ) ≤ 1024)))
    exact le_of_eq (by ring)
  · exact Ico_subset_Ico_right (Nat.sub_le m 64)
  · intro i _ _
    have hv := Pass.raised_nonneg hL (le_refl (0:ℝ)) i
    exact mul_nonneg (by positivity) (div_nonneg hv (by norm_num))

theorem FitsChain.bound {a : Chain}
    (ok : FitsChain (Summit.Cell G 340) k b g a)
    (s : Slice G (340+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Aligned U (period (340+50) (13*(k-1))) d m e L)
    (hm : m = localWidth k) (hw : m ≤ 3500) (he : e ≤ 44) (hk : 0 < k) :
    value m L a ≤ Chain.price d a := by
  obtain ⟨E,H,hs,ht⟩ := execute s ha hm hw he hk hm.ge ok.sep ok.each
  have eq : boundary m e a.ps = m - top a.ps ∧ phase z a.ps = 1 := by
    have ne := ok.ne
    cases h : a.ps with
    | nil => exact False.elim (ne h)
    | cons => exact ⟨rfl,rfl⟩
  rw [eq.1,eq.2] at hs
  have cnt := speed s ha hm ((top_le ok.sep).trans hm.ge) he ok.clock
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

theorem totalSpend51 {x y : ℕ} {cs : List Chain}
    (h : Good51 (Summit.Cell G 340) k b d g x y cs)
    (s : Slice G (340+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Aligned U (period (340+50) (13*(k-1))) d m e L)
    (hm : m = localWidth k) (hw : m ≤ 3500) (he : e ≤ 44) :
    ∑ i ∈ Ico 0 (m-64), Pass.raised L 0 i <
      ((d:ℝ)-frontCost (need d x y))/65536 := by
  have hh : (cs.map (value m L)).sum ≤ (cs.map (Chain.price d)).sum := by
    have imp : ∀ a ∈ cs, value m L a ≤ Chain.price d a :=
      fun a ha' => (h.each a ha').bound s ha hm hw he h.pos
    clear h
    induction cs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (imp _ (by simp)) (ih (fun i hi => imp i (List.mem_cons_of_mem _ hi)))
  have hx := (sumBound51 h ha.pos hm).trans hh
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.below
  exact lt_of_mul_lt_mul_left (hx.trans_lt h.price) (by positivity)

theorem route (G : Finset ℕ) : Law51 (Summit.Cell G 340) := by
  intro k b d g x y cs h
  by_contra hx
  obtain ⟨z,U,s⟩ := Opening.cell_slice h.pos hx
  obtain ⟨e,he,front⟩ := Pass.high51 (j:=(2*x+y)/3) s h.pos h.time h.upper h.correction (by omega)
  obtain ⟨hm,hp⟩ := width_ok k
  have hw : localWidth k ≤ 3500 := by have := h.limit; unfold localWidth; omega
  obtain ⟨L,ha⟩ := s.align (by omega) h.dhi hp e
  have hrem := aligned_rem ha (by unfold period; positivity)
  have hhigh := highBound51 (x:=x) (y:=y) (d:=d) hm ha.pos hrem (aligned_small ha h.dhi)
    (front _ _ ha hm hp)
  have hlow := totalSpend51 h s ha rfl hw he
  have ht := Pass.raised_total ha.pos (by omega : 0 < localWidth k) 0
  rw [← sum_Ico_consecutive (Pass.raised L 0) (by omega : 0 ≤ localWidth k - 64) (by omega : localWidth k - 64 ≤ localWidth k)] at ht
  linarith only [ht,hhigh,hlow,ha.entropy]

#print axioms FitsChain.bound
#print axioms totalSpend51
#print axioms route
end CollatzLocal.Narrow.DensityRoute.Port.IceBud
end
end
