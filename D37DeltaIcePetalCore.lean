module
public import D37DeltaIceLaw
public import D37DeltaIcePetalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The moving row and its standalone comparison may use different
radius certificates. The head correction and clocks use the original 51-bit law. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Petal
open Flower
open Finset Real
open Graph (width R)
open IceLine
open Opening (Slice Aligned period)
open Pass (State)
open BloomMasks (supported rank clearance masks reserve)
open IceFlower (earlier need speed highBound51)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {G U : Finset ℕ} {k b d d' g z m e : ℕ}
  {L C : Finset ℤ} {A : ℤ → ℤ} {ps : List Packet}

def GridSound : Prop :=
  ∀ {m v z : ℕ}, Clip.Grid5.cert m v z → Clip.Radius m v ((z:ℝ)/512)

theorem bound (hsound : GridSound) {m v z : ℕ} (h : Angle m v z) :
    Clip.Radius m v ((z:ℝ)/512) :=
  h.elim BloomMasks.bound (fun hg => hsound hg)

theorem gridMove (hsound : GridSound) {R t y n a v c : ℕ} (hs : State L C z m e R t y A)
    (hy : ¬3 ∣ y) (hm : 20 ≤ m) (_hw : m ≤ 3500)
    (gap : a+n+clearance v ≤ min m t) (hv : supported v)
    (hpos : 0 < n) (hang : Angle n v c) :
    ∃ (E : Finset ℤ) (A' : ℤ → ℤ),
      State L E z m e (R+13*rank v) a 1 A' ∧
      Pass.Move L C E a (a+n) (fun j => Gauss.shift ((c:ℝ)/512) ((j:ℝ)/2^n)) := by
  obtain ⟨hg,hr,hvr,hp⟩ := reserve hv
  have hgr := Pass.jump_growth (r:=R+13*rank v) hpos (by omega) (bound hsound hang)
  exact hs.move hy hm hg gap (by omega : a+(t-a)=t) (by omega)
    hvr hr (masks hv (by omega)) hgr

theorem execute (hsound : GridSound) {w : ℕ}
    (s : Slice G (1560+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Opening.Aligned U (period (1560+50) (13*(k-1))) d m e L)
    (hm : m = width k) (hw : m ≤ 3500) (he : e ≤ 44) (_hk : 0 < k)
    (lim : w ≤ m) (sep : separated w ps)
    (ready : ∀ p ∈ ps, FitsPacket (Summit.Cell G 1560) k b g p) :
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
    obtain ⟨E,A',hst,hmove⟩ := gridMove hsound hs hphase hlow hw gap head.mobile hp head.angle
    obtain ⟨B,A'',hsolo,hsingle⟩ := gridMove hsound h0 s.unit hlow hw gap0 head.alone hp head.angle'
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

theorem sumBound51 {P : ℕ → ℕ → ℕ → Prop} {x y : ℕ} {cs : List Chain}
    (hk : Good51 P k b d g x y cs)
    (hL : L.Nonempty) (hm : m = width k) :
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

theorem FitsChain.bound (hsound : GridSound) {a : Chain}
    (ok : FitsChain (Summit.Cell G 1560) k b g a)
    (s : Slice G (1560+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Aligned U (period (1560+50) (13*(k-1))) d m e L)
    (hm : m = width k) (hw : m ≤ 3500) (he : e ≤ 44) (hk : 0 < k) :
    value m L a ≤ Chain.price d a := by
  obtain ⟨E,H,hs,ht⟩ := execute hsound s ha hm hw he hk hm.ge ok.sep ok.each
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

theorem totalSpend51 (hsound : GridSound) {x y : ℕ} {cs : List Chain}
    (h : Good51 (Summit.Cell G 1560) k b d g x y cs)
    (s : Slice G (1560+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Aligned U (period (1560+50) (13*(k-1))) d m e L)
    (hm : m = width k) (hw : m ≤ 3500) (he : e ≤ 44) :
    ∑ i ∈ Ico 0 (m-64), Pass.raised L 0 i <
      ((d:ℝ)-frontCost (need d x y))/65536 := by
  have hh : (cs.map (value m L)).sum ≤ (cs.map (Chain.price d)).sum := by
    have imp : ∀ a ∈ cs, value m L a ≤ Chain.price d a :=
      fun a ha' => (h.each a ha').bound hsound s ha hm hw he h.pos
    clear h
    induction cs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (imp _ (by simp)) (ih (fun i hi => imp i (List.mem_cons_of_mem _ hi)))
  have hx := (sumBound51 h ha.pos hm).trans hh
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.below
  exact lt_of_mul_lt_mul_left (hx.trans_lt h.price) (by positivity)

theorem routeCore (hsound : GridSound) (G : Finset ℕ) : Law51 (Summit.Cell G 1560) := by
  intro k b d g x y cs h
  by_contra hx
  obtain ⟨z,U,s⟩ := Opening.cell_slice h.pos hx
  obtain ⟨e,he,front⟩ := Pass.high51 (j:=(2*x+y)/3) s h.pos h.time h.upper h.correction (by omega)
  obtain ⟨hm,hp⟩ := width_ok k
  have hw : width k ≤ 3500 := by have := h.limit; unfold Graph.width; omega
  obtain ⟨L,ha⟩ := s.align (by omega) h.dhi hp e
  have hrem := aligned_rem ha (by unfold period; positivity)
  have hhigh := highBound51 (x:=x) (y:=y) (d:=d) hm ha.pos hrem (aligned_small ha h.dhi)
    (front _ _ ha hm hp)
  have hlow := totalSpend51 hsound h s ha rfl hw he
  have ht := Pass.raised_total ha.pos (by omega : 0 < width k) 0
  rw [← sum_Ico_consecutive (Pass.raised L 0) (by omega : 0 ≤ width k - 64) (by omega : width k - 64 ≤ width k)] at ht
  linarith only [ht,hhigh,hlow,ha.entropy]

#print axioms FitsChain.bound
#print axioms totalSpend51
#print axioms routeCore
end CollatzLocal.Narrow.DensityRoute.Port.Petal
end
end
