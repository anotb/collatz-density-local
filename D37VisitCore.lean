module

public import Level.Five.GateNarrowActivePair
public import Level.Five.GateNarrowErrorEvents
public import Level.Five.GateNarrowErrorVariation
public import Level.Five.GateDownProjection
public import Level.Five.GateNarrowErrorProject
public import D37VisitBase
public import Level.Five.GateNarrowForecastLedger
public import Level.Five.GateNarrowLateSeedLift

/- D37VisitCap -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {t i S q m : ℕ} {A : Finset BWord} {a ξ : ℝ}

structure Slice (i S : ℕ) (ξ a : ℝ) (A : Finset BWord) : Prop where
  nonneg : 0 ≤ a
  width : a < 1/2^67 + 1/2^79
  mem : ∀ w ∈ A, w.length = S ∧ ones w = i ∧ ξ ≤ (boff w : ℝ) ∧ (boff w : ℝ) ≤ ξ+a

noncomputable def hist (A : Finset BWord) (t q : ℕ) (x : ResidueGroup q) : ℝ :=
  (3 : ℝ)^q * ∑ w ∈ A with ((bsrc w t).num : ResidueGroup q) = x, rawTerm t w

theorem hist_nonneg (A : Finset BWord) (t q : ℕ) (x : ResidueGroup q) :
    0 ≤ hist A t q x :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => rawTerm_nonneg _ _)

theorem hist_pair (A : Finset BWord) (t : ℕ) (g : ResidueGroup q → ℝ) :
    residueAvg q (fun x => hist A t q x * g x) = weigh t A g := by
  let y := fun w : BWord => ((bsrc w t).num : ResidueGroup q)
  have h (x : ResidueGroup q) : hist A t q x * g x =
      (3 : ℝ)^q * ∑ w ∈ A with y w = x, rawTerm t w * g (y w) := by
    rw [hist,mul_assoc,sum_mul]
    refine congrArg ((3 : ℝ)^q * ·) (sum_congr rfl fun u hu => ?_)
    rw [show y u = x from (mem_filter.mp hu).2]
  rw [residueAvg_def]
  simp only [h]
  rw [← mul_sum, inv_mul_cancel_left₀ (by positivity)]
  exact sum_fiberwise A y (fun u => rawTerm t u * g (y u))


theorem hist_le (hA : Slice i S ξ a A) (ht : 1 ≤ t) (x : ResidueGroup q) :
    hist A t q x ≤ a + 3 ^ (q+i) / 2 ^ S := by
  let g : ResidueGroup q → ℝ := fun y => if y = x then 1 else 0
  have hg (y : ResidueGroup q) : 0 ≤ g y := by unfold g; split <;> norm_num
  have hs := strip_spaced (q := q) ht hA.nonneg hA.mem le_rfl g
  simp only [abs_of_nonneg (hg _)] at hs
  rw [← hist_pair] at hs
  have hx : residueAvg q (fun y => hist A t q y * g y) =
      ((3 : ℝ)^q)⁻¹ * hist A t q x := by simp [residueAvg_def, g, mul_ite]
  have hm : residueAvg q g = ((3 : ℝ)^q)⁻¹ := by simp [residueAvg_def, g]
  rw [hx,hm,mul_comm (a + _)] at hs
  exact le_of_mul_le_mul_left hs (by positivity)

theorem hist_integral (hA : Slice i S ξ a A) (t : ℕ) (x : ResidueGroup q) :
    ∃ k : ℕ, hist A t q x = (k : ℝ) * (3 ^ (q+i) / 2 ^ S) := by
  let U := A.filter fun w => ((bsrc w t).num : ResidueGroup q) = x
  let B := U.filter fun w => BValid t w
  have he : (∑ w ∈ U, rawTerm t w) = ∑ _w ∈ B, (3:ℝ)^i / 2^S := by
    simp only [rawTerm, ← sum_filter]
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨h₁,h₂,_⟩ := hA.mem _ (mem_filter.mp (mem_filter.mp hw).1).1
    simp [bwt,h₁,h₂]
  refine ⟨B.card,?_⟩
  change (3:ℝ)^q * (∑ w ∈ U, rawTerm t w) = _
  rw [he,sum_const,nsmul_eq_mul,pow_add]
  ring


/-- Multiplicity and the advertised scaled cap, separately, for exact checking. -/
def Packed (n S : ℕ) (C : ℝ) : Prop :=
  ∃ k : ℕ, (1:ℝ)/2^67 + 1/2^79 ≤ k * (3^n/2^S) ∧
    Active.scale * (k * (3^n / 2^S)) ≤ C

theorem Packed.nonneg {C : ℝ} (hp : Packed m S C) : 0 ≤ C := by
  obtain ⟨k, _,h⟩ := hp
  exact (mul_nonneg Active.scale_pos.le (by positivity)).trans h

theorem hist_packed {C : ℝ} (hA : Slice i S ξ a A) (ht : 1 ≤ t)
    (hp : Packed (q+i) S C) (x : ResidueGroup q) :
    Active.scale * hist A t q x ≤ C := by
  obtain ⟨k,hk,hk'⟩ := hp
  have hx := hist_le hA ht x
  obtain ⟨l,hl⟩ := hist_integral hA t x
  have h : l ≤ k := by
    by_contra! h
    have h' : (k:ℝ) + 1 ≤ (l:ℝ) := by exact_mod_cast h
    have hd := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (3:ℝ)^(q+i) / 2^S)
    linarith only [hA.width, hk, hx, hl, hd]
  rw [hl]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))
    Active.scale_pos.le) hk'


#print axioms hist_pair
#print axioms hist_integral
#print axioms hist_packed

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitPair -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {t i S q m D : ℕ} {A : Finset BWord} {a ξ C : ℝ}

theorem pair_nonneg (hA : Slice i S ξ a A) (ht : 1 ≤ t)
    (hp : Packed (q+i) S C) {f : ResidueGroup D → ℝ} {hq : q ≤ D}
    (through : Through hq f) (hf : ∀ y, 0 ≤ f y) :
    Active.scale * weigh t A f ≤ C * residueAvg D f := by
  obtain ⟨g,rfl⟩ := through.factor
  have hg (x : ResidueGroup q) : 0 ≤ g x := by
    simpa only [Function.comp_apply, residueReduction_natCast, ZMod.natCast_zmod_val] using
      hf (x.val : ResidueGroup D)
  rw [weigh_lift,residueAvg_comp_residueReduction,← hist_pair]
  rw [residueAvg_def,residueAvg_def,mul_left_comm Active.scale,mul_left_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun x _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hist_packed hA ht hp x) (hg x)

theorem pair_upper (hA : Slice i S ξ a A) (ht : 1 ≤ t)
    (hp : Packed (q+i) S C) {f : ResidueGroup D → ℝ} {hq : q ≤ D}
    (through : Through hq f) (hf : residueAvg D f = 0) :
    Active.scale * weigh t A f ≤ C * (residueAvg D (fun y => |f y|) / 2) := by
  have hth : Through hq (fun y => |f y| + f y) := by
    intro x y h
    simp only [through h]
  have h := pair_nonneg hA ht hp hth (fun y => by linarith only [neg_le_abs (f y)])
  have he : weigh t A f ≤ weigh t A (fun y => |f y|) :=
    weigh_mono (fun y => le_abs_self _)
  rw [weigh_add,residueAvg_add,hf,add_zero] at h
  linarith only [h, mul_le_mul_of_nonneg_left he Active.scale_pos.le]


theorem pair_abs (hA : Slice i S ξ a A) (ht : 1 ≤ t)
    (hp : Packed (q+i) S C) (hm : m ≤ q) (hq : q ≤ D) (f : ResidueGroup D → ℝ) :
    |Active.scale * weigh t A (detail m q f)| ≤ C * projectionVariation m q f := by
  have hth := through_fixed hq (proj_detail_eq hm le_rfl f)
  have hneg : Through hq (fun x => -detail m q f x) := by
    intro x y h
    simp only [hth h]
  have hz : residueAvg D (fun x => -detail m q f x) = 0 := by
    have h := residueAvg_detail m q f
    rw [residueAvg_def] at h ⊢
    rw [sum_neg_distrib, mul_neg, h, neg_zero]
  have h := pair_upper hA ht hp hneg hz
  simp only [abs_neg] at h
  rw [show weigh t A (fun x => -detail m q f x) = -weigh t A (detail m q f) by
    simp only [weigh, mul_neg, sum_neg_distrib], mul_neg] at h
  exact abs_le.mpr ⟨neg_le.mp h, pair_upper hA ht hp hth (residueAvg_detail _ _ _)⟩

noncomputable def word (D : ℕ) (u : BWord) : ResidueGroup D → ℝ :=
  bT D (D - ones u) u (refDensity (D - ones u))

noncomputable def score (D n t : ℕ) (u : BWord) : ℝ :=
  Active.scale * proj n (word D u) (t : ResidueGroup D)

noncomputable def packet (D n t : ℕ) (A : Finset BWord) (v : BWord) : ℝ :=
  ∑ u ∈ A, score D n t (u ++ v)


theorem packet_eq (hA : Slice i S ξ a A) (t : ℕ) (hi : i ≤ m) (hm : m ≤ D)
    (v : BWord) (hv : ones v ≤ D-i) :
    packet D m t A v = Active.scale * weigh t A (proj (m-i) (word (D-i) v)) := by
  rw [packet,weigh,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have ho := (hA.mem u hu).2.1
  have he : word D (u ++ v) = bT D (D-ones u) u (word (D-ones u) v) := by
    funext y
    unfold word
    rw [ones_append, ← Nat.sub_sub]
    apply prefix_transfer (r := D-ones u) <;> omega
  rw [score, he, project_prefix (ho.trans_le hi) hm]
  have hc := bT_intCast (v := u) (show D - ones u + ones u ≤ D by omega)
    (proj (m-ones u) (word (D-ones u) v)) (t : ℤ)
  push_cast at hc
  rw [hc, ho]
  simp only [rawTerm, ite_mul, zero_mul]

theorem packet_nonneg (D m t : ℕ) (A : Finset BWord) (v : BWord) :
    0 ≤ packet D m t A v :=
  sum_nonneg fun _ _ => mul_nonneg Active.scale_pos.le
    (proj_nonneg _ (fun _ => bT_nonneg (fun _ => refDensity_nonneg _ _) _) _)

theorem packet_cap (hA : Slice i S ξ a A) (ht : 1 ≤ t)
    (hp : Packed q S C) (hi : i ≤ m) (hm : m ≤ q) (hq : q ≤ D)
    (v : BWord) (hv : ones v ≤ D-i) :
    packet D m t A v ≤ C * ((2:ℝ)^v.length)⁻¹ := by
  rw [packet_eq hA t hi (hm.trans hq) v hv]
  have hp' : Packed (q-i+i) S C := by rwa [Nat.sub_add_cancel (hi.trans hm)]
  have hth : Through (Nat.sub_le_sub_right hq i) (proj (m-i) (word (D-i) v)) :=
    through_fixed _ (proj_of_fixed_of_le (Nat.sub_le_sub_right hm i) (proj_idem _ _))
  have he := pair_nonneg hA ht hp' hth
    (proj_nonneg _ (fun _ => bT_nonneg (fun _ => refDensity_nonneg _ _) _))
  rwa [residueAvg_proj,word,residueAvg_bT (by omega),residueAvg_refDensity,mul_one] at he


theorem packet_change (hA : Slice i S ξ a A) (ht : 1 ≤ t)
    (hp : Packed q S C) (hi : i ≤ m) (hm : m ≤ q) (hq : q ≤ D)
    (v : BWord) (hv : ones v ≤ D-i) :
    |packet D q t A v - packet D m t A v| ≤
      C * projectionVariation (m-i) (q-i) (word (D-i) v) := by
  rw [packet_eq hA t (hi.trans hm) hq v hv,packet_eq hA t hi (hm.trans hq) v hv,
    ← mul_sub,← weigh_sub]
  have hp' : Packed (q-i+i) S C := by rwa [Nat.sub_add_cancel (hi.trans hm)]
  exact pair_abs hA ht hp' (Nat.sub_le_sub_right hm i) (Nat.sub_le_sub_right hq i) _


#print axioms pair_abs
#print axioms packet_eq
#print axioms packet_cap
#print axioms packet_change

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitScore -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {t i S q m n D : ℕ} {A : Finset BWord} {a ξ C : ℝ}

theorem score_nonneg (D n t : ℕ) (u : BWord) : 0 ≤ score D n t u :=
  mul_nonneg Active.scale_pos.le
    (proj_nonneg _ (fun _ => bT_nonneg (fun _ => refDensity_nonneg _ _) _) _)

theorem sum_score (D n t : ℕ) (A : Finset BWord) :
    ∑ u ∈ A, score D n t u = Active.scale * proj n (refHead D A) (t : ResidueGroup D) := by
  change _ = Active.scale * proj n (fun y => ∑ i ∈ A, word D i y) (t : ResidueGroup D)
  simp only [score,proj_sum n A (word D),mul_sum]

theorem sum_score_eq (hn : n ≤ D) (hA : ∀ u ∈ A, ones u ≤ n) (t : ℕ) :
    ∑ u ∈ A, score D n t u = Active.scale * refHead n A (t : ResidueGroup n) := by
  rw [sum_score, refHead_proj hn hA]
  simp only [residueReduction_natCast]

theorem score_continuation (hn : n ≤ D) {u : BWord} (hu : ones u ≤ n) (t : ℕ) :
    score D n t u = Active.scale * Active.continuation t (n-ones u) u := by
  rw [score,word,Active.proj_bT_total hn le_rfl hu]
  have he := bT_intCast (v := u) (show n - ones u + ones u ≤ D by omega)
    (refDensity (n - ones u)) (t : ℤ)
  push_cast at he
  rw [he]
  simp only [Active.continuation,rawTerm,ite_mul,zero_mul]

theorem score_raw (hn : n ≤ D) {u : BWord} (hu : ones u = n) (t : ℕ) :
    score D n t u = Active.scale * rawTerm t u := by
  rw [score_continuation hn hu.le,hu,Nat.sub_self,Active.continuation_zero]


theorem complete_single (u : BWord) (l : ℕ) :
    Renew.complete {u} (u.length+l) = (allWords l).image (fun v => u ++ v) := by
  ext w
  rw [Renew.complete, mem_filter, mem_allWords, mem_image]
  simp only [mem_singleton, exists_eq_left, mem_allWords]
  constructor
  · rintro ⟨h, v, rfl⟩
    exact ⟨v, by simpa only [List.length_append, Nat.add_right_inj] using h,rfl⟩
  · rintro ⟨v,rfl,rfl⟩
    exact ⟨List.length_append, v, rfl⟩

theorem score_complete (u : BWord) (l : ℕ) (h : u.length+l ≤ D) (n t : ℕ) :
    ∑ v ∈ allWords l, score D n t (u ++ v) = score D n t u := by
  have hf : BPrefixFree {u} := bPrefixFree_of_length (n:=u.length) (by simp)
  have he := Renew.refHead_complete hf (fun w hw => by
    rw [mem_singleton.mp hw]; exact Nat.le_add_right _ _) h
  calc
    _ = ∑ w ∈ Renew.complete {u} (u.length+l), score D n t w := by
      rw [complete_single,sum_image]
      exact fun _ _ _ _ he => List.append_cancel_left he
    _ = ∑ w ∈ ({u} : Finset BWord),score D n t w := by rw [sum_score,sum_score,he]
    _ = _ := sum_singleton _ _

noncomputable def rho (m q i : ℕ) : ℝ :=
  if m ≤ i then 1 else projectionVariation (m-i) (q-i) (refDensity (q-i))

theorem rho_nonneg (m q i : ℕ) : 0 ≤ rho m q i := by
  unfold rho
  split
  · exact zero_le_one
  · unfold projectionVariation
    rw [residueAvg_def]
    exact div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)) (by norm_num)

theorem lower_ambient {s : ℕ} (hm : m ≤ q) (hq : q ≤ s) :
    projectionVariation m q (refDensity s) = projectionVariation m q (refDensity q) := by
  have h (r : ℕ) (hr : q ≤ r) :
      projectionVariation m q (refDensity r) = Descent.dist hm / 2 := by
    rw [Descent.dist_proj hm hr]
    rfl
  rw [h _ hq,h _ le_rfl]


theorem packet_diff (hA : Slice i S ξ a A) (ht : 1 ≤ t)
    (hp : Packed q S C) (hi : i ≤ m) (hm : m ≤ q) (hq : q ≤ D)
    (v : BWord) (hv : ones v ≤ D-i) :
    |packet D q t A v - packet D m t A v| ≤
      C * ((2:ℝ)^v.length)⁻¹ * rho m q (i+ones v) := by
  refine (packet_change hA ht hp hi hm hq v hv).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hp.nonneg
  unfold rho word
  split
  · refine (Renew.variation_le_mass _ _ (fun x => bT_nonneg
      (fun _ => refDensity_nonneg _ _) x)).trans_eq ?_
    rw [residueAvg_bT (by omega),residueAvg_refDensity]
  · have h₁ : ones v ≤ m-i := by omega
    rw [variation_prefix h₁ (Nat.sub_le_sub_right hm i) (Nat.sub_le_sub_right hq i),
      lower_ambient (by omega) (by omega),Nat.sub_sub,Nat.sub_sub]


#print axioms score_complete
#print axioms packet_diff
#print axioms score_continuation

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitRisk -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def ok (w : Window) (i : ℕ) : Prop := w.low ≤ i ∧ i ≤ w.high
instance (w : Window) (i : ℕ) : Decidable (ok w i) := by unfold ok; infer_instance

def Ordered (D : ℕ) : List Window → ℕ → Prop
  | [], S => S ≤ D
  | w :: ws, S => S ≤ w.date ∧ Ordered D ws w.date

/-- The first argument of the payoff counts the tests strictly after rejection. -/
noncomputable def reject : List Window → ℕ → ℕ → (ℕ → BWord → ℝ) → ℝ
  | [], _, _, _ => 0
  | w :: ws, S, i, f => ∑ v ∈ allWords (w.date-S),
      if ok w (i + ones v)
      then reject ws w.date (i+ones v) (fun k x => f k (v ++ x))
      else f ws.length v

noncomputable def restricted (D n t : ℕ) (ws : List Window) (u : BWord) : ℝ :=
  score D n t u - reject ws u.length (ones u) (fun _ v => score D n t (u ++ v))

noncomputable def charge (m q : ℕ) (fresh : ℕ) (ws : List Window) (S i : ℕ) : ℝ :=
  reject ws S i (fun k v => ((2:ℝ)^v.length)⁻¹ *
    if k < fresh then 1 else rho m q (i + ones v))

variable {D m q t S i : ℕ} {a ξ C : ℝ} {A : Finset BWord}
  {ws : List Window} {w : Window}

theorem Ordered.le (h : Ordered D ws S) : S ≤ D := by
  induction ws generalizing S with
  | nil => exact h
  | cons w ws ih =>
    rw [Ordered] at h
    exact h.1.trans (ih h.2)

theorem reject_nil (S i : ℕ) (f : ℕ → BWord → ℝ) : reject [] S i f = 0 := rfl

theorem reject_zero (ws : List Window) (S i : ℕ) :
    reject ws S i (fun _ _ => 0) = 0 := by
  induction ws generalizing S i with
  | nil => rfl
  | cons w ws ih => simp [reject, ih]

theorem reject_sub (ws : List Window) (S i : ℕ) (f g : ℕ → BWord → ℝ) :
    reject ws S i (fun k v => f k v - g k v) = reject ws S i f - reject ws S i g := by
  induction ws generalizing S i f g with
  | nil => simp [reject]
  | cons w ws ih =>
    rw [reject,reject,reject,← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    split
    · exact ih _ _ (fun k x => f k (v ++ x)) (fun k x => g k (v ++ x))
    · rfl


theorem reject_mul (ws : List Window) (S i : ℕ) (C : ℝ) (f : ℕ → BWord → ℝ) :
    reject ws S i (fun k v => C * f k v) = C * reject ws S i f := by
  induction ws generalizing S i f with
  | nil => simp [reject]
  | cons w ws ih =>
    rw [reject,reject,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    split
    · exact ih _ _ (fun k x => f k (v ++ x))
    · rfl

theorem reject_sum (ws : List Window) (S i : ℕ) (A : Finset BWord)
    (f : BWord → ℕ → BWord → ℝ) :
    reject ws S i (fun k v => ∑ u ∈ A, f u k v) = ∑ u ∈ A, reject ws S i (f u) := by
  induction ws generalizing S i f with
  | nil => simp [reject]
  | cons w ws ih =>
    simp only [reject]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : ok w (i+ones u)
    · simp only [ite_eq_left hu]
      exact ih _ _ (fun v k x => f v k (u ++ x))
    · simp only [ite_eq_right hu]

theorem reject_dom (h : Ordered D ws S) (i : ℕ)
    (f g : ℕ → BWord → ℝ) (hf : ∀ k v, S + v.length ≤ D → |f k v| ≤ g k v) :
    |reject ws S i f| ≤ reject ws S i g := by
  induction ws generalizing S i f g with
  | nil => simp [reject]
  | cons w ws ih =>
    rw [Ordered] at h
    rw [reject,reject]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
    have hl := mem_allWords.mp hv
    have hs := h.1
    split
    · apply ih h.2
      intro k x hx
      exact hf k (v ++ x) (by rw [List.length_append]; omega)
    · have hD := h.2.le
      exact hf _ _ (by omega)

theorem reject_excess (ws : List Window) (S i : ℕ) (f : ℕ → BWord → ℝ)
    (h : ∀ k v, k < ws.length → f k v = 0) : reject ws S i f = 0 := by
  induction ws generalizing S i f with
  | nil => rfl
  | cons w ws ih =>
    rw [reject]
    refine sum_eq_zero fun v _ => ?_
    split
    · apply ih
      intro k x hk
      exact h _ _ (by simp only [List.length_cons]; omega)
    · exact h _ _ (by simp)


theorem reject_cut (held fresh : List Window) (S i : ℕ) (f : BWord → ℝ) :
    reject (held ++ fresh) S i (fun k v => if k < fresh.length then 0 else f v) =
      reject held S i (fun _ v => f v) := by
  induction held generalizing S i f with
  | nil =>
    rw [List.nil_append,reject_nil]
    exact reject_excess _ _ _ _ fun k v h => ite_eq_left h
  | cons w ws ih =>
    rw [List.cons_append,reject,reject]
    refine sum_congr rfl fun v _ => ?_
    split
    · exact ih _ _ (fun x => f (v ++ x))
    · exact ite_eq_right (by simp only [List.length_append]; omega)

theorem restricted_nil (D n t : ℕ) (u : BWord) : restricted D n t [] u = score D n t u := by
  rw [restricted,reject_nil,sub_zero]

theorem restricted_cons {u : BWord} (h : Ordered D (w :: ws) u.length) (m t : ℕ) :
    restricted D m t (w :: ws) u =
      ∑ v ∈ allWords (w.date-u.length),
        if ok w (ones (u ++ v)) then restricted D m t ws (u ++ v) else 0 := by
  rw [Ordered] at h
  have h₁ := h.1
  have h₂ := h.2.le
  rw [restricted,reject, ← score_complete u (w.date-u.length) (by omega) m t, ← sum_sub_distrib]
  refine sum_congr rfl fun v hv => ?_
  have hv' : (u ++ v).length = w.date := by rw [List.length_append,mem_allWords.mp hv]; omega
  rw [ones_append]
  split
  · simp only [restricted,ones_append,hv',List.append_assoc]
  · exact sub_self _

theorem sum_restricted (hA : Slice i S ξ a A) (D n t : ℕ) (ws : List Window) :
    ∑ u ∈ A, restricted D n t ws u =
      packet D n t A [] - reject ws S i (fun _ v => packet D n t A v) := by
  simp only [packet,List.append_nil]
  rw [reject_sum ws S i A (fun u _ v => score D n t (u ++ v)), ← sum_sub_distrib]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hl,ho,_⟩ := hA.mem _ hu
  rw [restricted,hl,ho]


theorem reject_diff (hA : Slice i S ξ a A) (ht : 1 ≤ t)
    (hp : Packed q S C) (hi : i ≤ m) (hm : m ≤ q) (hq : q ≤ D)
    (hiS : i ≤ S) (held fresh : List Window) (h : Ordered D (held ++ fresh) S) :
    |reject (held ++ fresh) S i (fun _ v => packet D q t A v) -
      reject held S i (fun _ v => packet D m t A v)| ≤
      C * charge m q fresh.length (held ++ fresh) S i := by
  rw [← reject_cut held fresh S i (packet D m t A), ← reject_sub, charge, ← reject_mul]
  refine reject_dom h i _ _ fun k v hv => ?_
  have hv' : ones v ≤ D-i := by have := ones_le_length v; omega
  split
  · rw [sub_zero,abs_of_nonneg (packet_nonneg _ _ _ _ _),mul_one]
    exact packet_cap hA ht hp (hi.trans hm) le_rfl hq v hv'
  · rw [← mul_assoc]
    exact packet_diff hA ht hp hi hm hq v hv'

theorem slice_diff (hA : Slice i S ξ a A) (ht : 1 ≤ t)
    (hp : Packed q S C) (hi : i ≤ m) (hm : m ≤ q) (hq : q ≤ D)
    (hiS : i ≤ S) (held fresh : List Window) (h : Ordered D (held ++ fresh) S) :
    |∑ u ∈ A, restricted D q t (held ++ fresh) u - ∑ u ∈ A, restricted D m t held u| ≤
      C * (rho m q i + charge m q fresh.length (held ++ fresh) S i) := by
  rw [sum_restricted hA,sum_restricted hA,sub_sub_sub_comm,mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ (reject_diff hA ht hp hi hm hq hiS held fresh h))
  simpa [ones] using packet_diff hA ht hp hi hm hq [] (by simp [ones])


#print axioms reject_dom
#print axioms restricted_cons
#print axioms slice_diff

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitScalar -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open Real

structure Floors (y : ℕ → ℝ) : Prop where
  pos : ∀ j, 22 ≤ j → j ≤ 30 → 0 < y j
  prior : ∀ j, 22 ≤ j → j ≤ 25 → y 25 ≤ y j
  debit : ∀ j, 25 ≤ j → j < 30 →
    y (j+1) + (forecastE j * √(y (j-3)) + forecastF j) ≤ y j
  last : forecastY 30 ≤ y 30
  older : ∀ j, 27 ≤ j → j < 30 → y j * forecastY 30 ≤ y 30 * forecastY j

variable {y X B : ℕ → ℝ}

def Relative (X y : ℕ → ℝ) (j : ℕ) (a : ℝ) : Prop :=
  1 ≤ a ∧ X j = a * y j ∧ ∀ i, 22 ≤ i → i ≤ j → X i ≤ a * y i

theorem scale_of_caps (hy : Floors y)
    (h : y 25 ≤ X 25) (hp : ∀ i, 22 ≤ i → i < 25 → X i - X 25 ≤ y i - y 25) :
    ∃ a, Relative X y 25 a := by
  have hz := hy.pos 25 (by decide) (by decide)
  let a := X 25 / y 25
  have ha : 1 ≤ a := (one_le_div hz).mpr h
  have he : X 25 = a * y 25 := (div_mul_cancel₀ _ hz.ne').symm
  refine ⟨a,ha,he,fun i hi hj => ?_⟩
  rcases hj.eq_or_lt with rfl|hlt
  · exact he.le
  have hx := le_mul_of_one_le_left (sub_nonneg.mpr (hy.prior i hi hlt.le)) ha
  linarith only [hp i hi hlt, he, hx]


theorem Relative.step (hy : Floors y)
    {j : ℕ} {a : ℝ} (hj : 25 ≤ j) (hu : j < 30)
    (h : Relative X y j a) (hB : B j ≤ X (j-3))
    (loss : X j - X (j+1) ≤ forecastE j * √(B j) + forecastF j) :
    ∃ b, Relative X y (j+1) b := by
  obtain ⟨ha,he,hp⟩ := h
  have ha' := zero_le_one.trans ha
  have hy₀ := hy.pos (j-3) (by omega) (by omega)
  have hy₁ := hy.pos (j+1) (by omega) (by omega)
  have hs : √(B j) ≤ a * √(y (j-3)) := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg ha' (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow,Real.sq_sqrt hy₀.le]
    exact hB.trans ((hp _ (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [ha] : a ≤ a^2) hy₀.le))
  have hx : a * y (j+1) ≤ X (j+1) := by
    have h₁ := mul_le_mul_of_nonneg_left (hy.debit j hj hu) ha'
    have h₂ := mul_le_mul_of_nonneg_left hs (by unfold forecastE; positivity : 0 ≤ forecastE j)
    have h₃ := le_mul_of_one_le_left (by unfold forecastF; positivity : 0 ≤ forecastF j) ha
    linarith only [h₁,h₂,h₃,loss,he]
  let b := X (j+1) / y (j+1)
  have hb : a ≤ b := (le_div_iff₀ hy₁).mpr hx
  have he' : X (j+1) = b * y (j+1) := (div_mul_cancel₀ _ hy₁.ne').symm
  refine ⟨b,ha.trans hb,he',fun i hi hil => ?_⟩
  rcases hil.eq_or_lt with rfl|hlt
  · exact he'.le
  exact (hp _ hi (by omega)).trans (mul_le_mul_of_nonneg_right hb (hy.pos _ hi (by omega)).le)


theorem ratio_restart (hy : Floors y)
    (h : y 25 ≤ X 25) (hp : ∀ i, 22 ≤ i → i < 25 → X i - X 25 ≤ y i - y 25)
    (hB : ∀ j, 25 ≤ j → j < 30 → B j ≤ X (j-3))
    (loss : ∀ j, 25 ≤ j → j < 30 → X j - X (j+1) ≤ forecastE j * √(B j) + forecastF j) :
    forecastY 30 ≤ X 30 ∧
      ∀ i, 27 ≤ i → i < 30 → X i * forecastY 30 ≤ X 30 * forecastY i := by
  have iter (j : ℕ) (hj : 25 ≤ j) (hu : j ≤ 30) : ∃ a, Relative X y j a := by
    induction j, hj using Nat.le_induction with
    | base => exact scale_of_caps hy h hp
    | succ j hj ih =>
      obtain ⟨a,ha⟩ := ih (by omega)
      exact ha.step hy hj hu (hB j hj hu) (loss j hj hu)
  obtain ⟨a,ha,he,hp'⟩ := iter 30 (by decide) (by decide)
  rw [he]
  refine ⟨hy.last.trans (le_mul_of_one_le_left (hy.pos 30 (by decide) le_rfl).le ha), ?_⟩
  intro i hi hu
  have hf : 0 ≤ forecastY 30 := by unfold forecastY; positivity
  refine (mul_le_mul_of_nonneg_right (hp' i (by omega) hu.le) hf).trans ?_
  rw [mul_assoc,mul_assoc _ (y 30)]
  exact mul_le_mul_of_nonneg_left (hy.older i hi hu) (zero_le_one.trans ha)


#print axioms ratio_restart

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitFrame -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def children (w : Window) (u : BWord) : Finset BWord :=
  (allWords (w.date-u.length)).filter fun v => ok w (ones (u ++ v))

def extend (A : Finset BWord) (w : Window) : Finset BWord :=
  A.biUnion fun u => (children w u).image fun v => u ++ v

structure Frame (w : Window) (ξ a : ℝ) (A : Finset BWord) : Prop where
  nonneg : 0 ≤ a
  width : a < 1/2^67 + 1/2^79
  mem : ∀ u ∈ A, u.length = w.date ∧ ok w (ones u) ∧
    ξ ≤ (boff u : ℝ) ∧ (boff u : ℝ) ≤ ξ + a

def Offset (w : Window) (q : ℕ) : Prop :=
  117*q + 200*(w.high+100) ≤ 200*w.date

noncomputable def fee (w : Window) (m q : ℕ) (C : ℝ) (held fresh : List Window) : ℝ :=
  ∑ i ∈ Icc w.low w.high, C * (rho m q i + charge m q fresh.length (held ++ fresh) w.date i)

noncomputable def forecast (D n t : ℕ) (ws : List Window) (A : Finset BWord) : ℝ :=
  ∑ u ∈ A, restricted D n t ws u

variable {D m q t S i : ℕ} {a ξ C : ℝ} {A : Finset BWord}
  {ws : List Window} {w z : Window}

theorem Frame.prefixFree (hA : Frame w ξ a A) : BPrefixFree A :=
  bPrefixFree_of_length fun u hu => (hA.mem u hu).1

theorem Frame.slice (hA : Frame w ξ a A) (i : ℕ) :
    Slice i w.date ξ a (A.filter fun u => ones u = i) := by
  refine ⟨hA.nonneg,hA.width,fun u hu => ?_⟩
  rw [mem_filter] at hu
  obtain ⟨hl,_,hx⟩ := hA.mem u hu.1
  exact ⟨hl,hu.2,hx⟩

theorem mem_extend {x : BWord} :
    x ∈ extend A z ↔ ∃ u ∈ A, ∃ v ∈ children z u, u ++ v = x := by
  simp only [extend,mem_biUnion,mem_image]

private theorem pay_nat {x y t r k : ℕ}
    (ho : 117*k + 200*(r+100) ≤ 200*t) (hi : x ≤ r) (hv : x+y ≤ k) :
    317*(x+y)+200*100 ≤ 200*(t+y) := by
  calc
    _ = 117*(x+y) + 200*(x+100) + 200*y := by ring
    _ ≤ 117*k + 200*(r+100) + 200*y :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hv)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _))) _
    _ ≤ _ := by rw [Nat.mul_add 200 t y]; exact Nat.add_le_add_right ho _

theorem Offset.step (ho : Offset w q) {u v : BWord} (hl : u.length = w.date)
    (hi : ones u ≤ w.high) (hv : ones (u ++ v) ≤ q) :
    (bwt u : ℝ) * (boff v : ℝ) ≤ 1 / 2 ^ 100 := by
  unfold Offset at ho
  rw [ones_append] at hv
  have hp : (3 : ℝ) ^ (ones u + ones v) * 2 ^ 100 ≤ 2 ^ (u.length + ones v) :=
    Active.power_pay (by rw [hl]; exact pay_nat ho hi hv)
  have hwt : (bwt u : ℝ) = 3 ^ ones u / 2 ^ u.length := by simp [bwt]
  rw [hwt]
  refine (mul_le_mul_of_nonneg_left
    ((Active.boff_count_bound v).trans (sub_le_self _ zero_le_one)) (by positivity)).trans ?_
  rw [div_pow, div_mul_div_comm, ← pow_add, ← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hp


theorem Frame.next (hA : Frame w ξ a A) (ho : Offset w q)
    (hz : z.high ≤ q) (hs : w.date ≤ z.date)
    (ha : a + 1/2^100 < 1/2^67 + 1/2^79) :
    Frame z ξ (a + 1/2^100) (extend A z) := by
  refine ⟨add_nonneg hA.nonneg (by positivity),ha, ?_⟩
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_extend.mp hx
  obtain ⟨hl,hi,hξ,ha'⟩ := hA.mem u hu
  obtain ⟨hv,hok⟩ := mem_filter.mp hv
  have hlen := mem_allWords.mp hv
  refine ⟨by rw [List.length_append]; omega,hok,?_⟩
  have hstep := ho.step (v:=v) hl hi.2 (hok.2.trans hz)
  rw [boff_append, Rat.cast_add, Rat.cast_mul]
  have hnn : 0 ≤ (bwt u : ℝ) * (boff v : ℝ) :=
    mul_nonneg (by simp only [bwt,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]; positivity)
      (Rat.cast_nonneg.mpr (boff_nonneg v))
  constructor <;> linarith only [hstep,hξ,ha',hnn]

theorem forecast_nil (D n t : ℕ) (A : Finset BWord) :
    forecast D n t [] A = ∑ u ∈ A, score D n t u := by
  simp only [forecast,restricted_nil]

theorem forecast_cons (hA : Frame w ξ a A)
    (h : Ordered D (z::ws) w.date) (m t : ℕ) :
    forecast D m t (z::ws) A = forecast D m t ws (extend A z) := by
  unfold forecast extend
  rw [seed_prefix_sum hA.prefixFree (children z)]
  refine sum_congr rfl fun u hu => ?_
  have h' : Ordered D (z::ws) u.length := by rwa [(hA.mem _ hu).1]
  rw [restricted_cons h',children,sum_filter]

theorem forecast_fibers (hA : Frame w ξ a A) (D m t : ℕ) (ws : List Window) :
    forecast D m t ws A = ∑ i ∈ Icc w.low w.high,
      ∑ u ∈ A with ones u = i, restricted D m t ws u := by
  exact (sum_fiberwise_of_maps_to (s := A) (t := Icc w.low w.high) (g := ones)
    (fun u hu => mem_Icc.mpr (hA.mem u hu).2.1) (restricted D m t ws)).symm


theorem forecast_diff (hA : Frame w ξ a A) (ht : 1 ≤ t)
    (hp : Packed q w.date C) (hi : w.high ≤ m) (hm : m ≤ q) (hq : q ≤ D)
    (ho : Offset w q) (held fresh : List Window) (h : Ordered D (held ++ fresh) w.date) :
    |forecast D q t (held ++ fresh) A - forecast D m t held A| ≤
      fee w m q C held fresh := by
  rw [forecast_fibers hA,forecast_fibers hA,←sum_sub_distrib,fee]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hju := (mem_Icc.mp hj).2
  exact slice_diff (hA.slice j) ht hp (hju.trans hi) hm hq
    (by unfold Offset at ho; omega) held fresh h

theorem forecast_step (hA : Frame w ξ a A) (ht : 1 ≤ t)
    (hp : Packed q w.date C) (hi : w.high ≤ m) (hm : m ≤ q) (hq : q ≤ D)
    (ho : Offset w q) (held fresh : List Window) (h : Ordered D (held ++ fresh) w.date)
    (he : held ++ fresh = z :: ws) :
    |forecast D q t ws (extend A z) - forecast D m t held A| ≤
      fee w m q C held fresh := by
  have h' : Ordered D (z :: ws) w.date := he ▸ h
  rw [← forecast_cons hA h',←he]
  exact forecast_diff hA ht hp hi hm hq ho held fresh h


#print axioms forecast_step
#print axioms Frame.next

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitSelect -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {A : Finset BWord} {ξ : ℝ} {t D : ℕ} {k : Fin 8}

theorem thin {α : Type*} [DecidableEq α] (V : Finset α) (f : α → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (h : T ≤ ∑ x ∈ V, f x) (hf : ∀ x ∈ V, f x ≤ 1) :
    ∃ W ⊆ V, T ≤ ∑ x ∈ W, f x ∧ (∑ x ∈ W, f x) ≤ T+1 := by
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨∅,Subset.rfl,h,?_⟩
    rw [sum_empty]
    linarith
  | @insert x V hx ih =>
    by_cases hV : T ≤ ∑ y ∈ V, f y
    · obtain ⟨W,hW,h₁,h₂⟩ := ih hV (fun y hy => hf y (mem_insert_of_mem hy))
      exact ⟨W,hW.trans (subset_insert _ _),h₁,h₂⟩
    · refine ⟨insert x V,Subset.rfl,h,?_⟩
      rw [sum_insert hx,add_comm]
      exact add_le_add (le_of_not_ge hV) (hf x (mem_insert_self _ _))

theorem word_bound {u : BWord} (ho : ones u ≤ 1560) (hl : 2665 ≤ u.length)
    (x : ResidueGroup 1560) : Active.scale * word 1560 u x ≤ 1 := by
  have hm : residueAvg 1560 (word 1560 u) = ((2:ℝ)^u.length)⁻¹ := by
    rw [word,residueAvg_bT (by omega),residueAvg_refDensity,mul_one]
  have hf (y : ResidueGroup 1560) : 0 ≤ word 1560 u y :=
    bT_nonneg (fun _ => refDensity_nonneg _ _) _
  have h : word 1560 u x ≤ (3:ℝ)^1560 * ((2:ℝ)^u.length)⁻¹ := by
    rw [←hm,residueAvg_def,mul_inv_cancel_left₀ (by positivity)]
    exact single_le_sum (fun y _ => hf y) (mem_univ x)
  refine (mul_le_mul_of_nonneg_left h Active.scale_pos.le).trans ?_
  rw [←mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  rw [Active.scale,mul_right_comm,← pow_succ']
  exact Active.power_pay (by omega)

theorem first_ge : ∀ k, 2665 ≤ (first k).date := by decide +kernel


noncomputable def width₀ : ℝ := 1/2^67 + 1/2^79 - 500/2^100

theorem opening_thin (hA : Eligible (first k) ξ A)
    (h : (quote k : ℝ) / 10000 ≤ initial A t) (hD : 1560 ≤ D) :
    ∃ B ⊆ A, Frame (first k) ξ width₀ B ∧
      (quote k : ℝ) / 10000 ≤ forecast D 1560 t [] B ∧
      forecast D 1560 t [] B ≤ (quote k : ℝ) / 10000 + 1 := by
  let f := fun u => Active.scale * word 1560 u (t : ResidueGroup 1560)
  have init (V : Finset BWord) : initial V t = ∑ u ∈ V, f u := by
    unfold initial refHead headLaw
    rw [mul_sum]
    rfl
  have ho (u : BWord) (hu : u ∈ A) : ones u ≤ 1560 :=
    (hA.2.2 u hu).2.2.1.trans (first_bound k).1.le
  have hf (u : BWord) (hu : u ∈ A) : f u ≤ 1 :=
    word_bound (ho u hu) ((first_ge k).trans (hA.2.2 _ hu).1.ge) _
  rw [init] at h
  obtain ⟨B,hB,hL,hU⟩ := thin A f (by positivity) h hf
  refine ⟨B,hB,?_,?_⟩
  · refine ⟨by norm_num [width₀],by norm_num [width₀],fun u hu => ?_⟩
    obtain ⟨hl,h₁,h₂,hξ,hx⟩ := hA.2.2 _ (hB hu)
    exact ⟨hl,⟨h₁,h₂⟩,hξ,by unfold width₀; linarith only [hx]⟩
  · rw [forecast_nil,sum_score_eq hD (fun u hu => ho u (hB hu))]
    change (quote k : ℝ)/10000 ≤ initial B t ∧ initial B t ≤ (quote k : ℝ)/10000 + 1
    rw [init]
    exact ⟨hL,hU⟩


#print axioms thin
#print axioms word_bound
#print axioms opening_thin

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitRun -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Stage where
  n : ℕ
  window : Window
  held : List Window

def Cost (w : Window) (m q : ℕ) (held fresh : List Window) (b : ℝ) : Prop :=
  ∃ C, Packed q w.date C ∧ fee w m q C held fresh ≤ b

structure Step (D : ℕ) (x y : Stage) (b : ℝ) : Prop where
  low : x.window.high ≤ x.n
  high : y.window.high ≤ y.n
  mono : x.n ≤ y.n
  le : y.n ≤ D
  time : Ordered D (y.window :: y.held) x.window.date
  space : Offset x.window y.n
  payment : ∃ fresh, x.held ++ fresh = y.window :: y.held ∧
      Cost x.window x.n y.n x.held fresh b

inductive Run (D : ℕ) : Stage → Stage → ℕ → ℝ → Prop
  | stay (x : Stage) : Run D x x 0 0
  | step {x y z : Stage} {n : ℕ} {b c : ℝ} :
      Run D x y n b → Step D y z c → Run D x z (n+1) (b+c)

noncomputable def Stage.mass (x : Stage) (D t : ℕ) (A : Finset BWord) : ℝ :=
  forecast D x.n t x.held A

variable {x y z : Stage} {A : Finset BWord} {ξ a b c : ℝ} {D t n : ℕ}

theorem Step.apply (hs : Step D x y b) (hA : Frame x.window ξ a A)
    (ht : 1 ≤ t) (ha : a + 1/2^100 < 1/2^67 + 1/2^79) :
    Frame y.window ξ (a + 1/2^100) (extend A y.window) ∧
      |y.mass D t (extend A y.window) - x.mass D t A| ≤ b := by
  obtain ⟨fresh,he,C,hp,hf⟩ := hs.payment
  have ho := hs.time
  rw [Ordered] at ho
  refine ⟨hA.next hs.space hs.high ho.1 ha,?_⟩
  have hu : Ordered D (x.held ++ fresh) x.window.date := by rw [he]; exact hs.time
  exact (forecast_step hA ht hp hs.low hs.mono hs.le hs.space x.held fresh hu he).trans hf


theorem Run.apply (hr : Run D x y n b) (hA : Frame x.window ξ a A)
    (ht : 1 ≤ t) (ha : a + n/2^100 < 1/2^67 + 1/2^79) :
    ∃ B, Frame y.window ξ (a + n/2^100) B ∧ |y.mass D t B - x.mass D t A| ≤ b := by
  induction hr with
  | stay =>
    refine ⟨A,by simpa using hA,?_⟩
    simp
  | @step y z n b c hr hs ih =>
    rw [Nat.cast_succ,add_div,←add_assoc] at ha ⊢
    obtain ⟨B,hB,hb⟩ := ih (by linarith)
    obtain ⟨hC,hc⟩ := hs.apply hB ht ha
    refine ⟨_,hC,?_⟩
    rw [add_comm b c]
    exact (abs_sub_le _ (y.mass D t B) _).trans (add_le_add hc hb)

def start (k : Fin 8) : Stage := ⟨1560,first k,[]⟩

def w39 : Window := ⟨11299,5196,5951⟩
def w40 : Window := ⟨11805,5436,6216⟩
def w41 : Window := ⟨12345,5708,6491⟩
def s39 : Stage := ⟨6776,w39,[w40,w41]⟩
def s40 : Stage := ⟨7080,w40,[w41]⟩
def s41 : Stage := ⟨7399,w41,[]⟩

noncomputable def mass (D n t : ℕ) (A : Finset BWord) : ℝ :=
  ∑ u ∈ A, score D n t u


structure Tail (D : ℕ) (a b c : ℝ) : Prop where
  entry : Step D s39 s40 a
  next : Step D s40 s41 b
  last : Cost w41 7399 7740 [] [] c

structure Track (D t : ℕ) (a b c : ℝ) (A : Finset BWord) : Prop where
  first : |mass D 7080 t A - mass D 6776 t A| ≤ a
  next : |mass D 7399 t A - mass D 7080 t A| ≤ b
  last : |mass D 7740 t A - mass D 7399 t A| ≤ c

theorem Tail.apply {r : ℝ} (hx : Tail D a b c)
    (hA : Frame w39 ξ r A) (ht : 1 ≤ t) (hd : 12345 ≤ D)
    (hr : r + 2/2^100 < 1/2^67 + 1/2^79) :
    ∃ B, Frame w41 ξ (r + 2/2^100) B ∧
      s39.mass D t A = mass D 6776 t B ∧ Track D t a b c B := by
  let E := extend A w40
  let B := extend E w41
  obtain ⟨hE,h₁⟩ := hx.entry.apply hA ht (by linarith)
  obtain ⟨hB,h₂⟩ := hx.next.apply hE ht (by linarith)
  change Frame w40 ξ (r + 1/2^100) E at hE
  change Frame w41 ξ (r + 1/2^100 + 1/2^100) B at hB
  have he (n : ℕ) : forecast D n t [w41] E = mass D n t B := by
    have ho : Ordered D [w41] w40.date := by
      simp only [Ordered,w40,w41]
      exact ⟨by decide,hd⟩
    rw [forecast_cons hE ho,forecast_nil]
    rfl
  have h39 : s39.mass D t A = mass D 6776 t B := by
    change forecast D 6776 t [w40,w41] A = _
    exact (forecast_cons hA (show Ordered D [w40,w41] w39.date from hx.entry.time) _ _).trans (he _)
  have h40 : s40.mass D t E = mass D 7080 t B := he _
  have h41 : s41.mass D t B = mass D 7399 t B := forecast_nil _ _ _ _
  change |s40.mass D t E - s39.mass D t A| ≤ a at h₁
  change |s41.mass D t B - s40.mass D t E| ≤ b at h₂
  rw [h40,h39] at h₁
  rw [h41,h40] at h₂
  refine ⟨B,?_,h39,h₁,h₂,?_⟩
  · rwa [show r + 2/2^100 = r + 1/2^100 + 1/2^100 by ring]
  · obtain ⟨C,hp,hc⟩ := hx.last
    have ho : Offset w41 7740 := by unfold Offset; decide
    have hh : Ordered D ([] ++ []) w41.date := hd
    have hx' := forecast_diff hB ht hp (m:=7399) (by decide) (by decide)
      (by omega) ho [] [] hh
    simp only [List.nil_append,forecast_nil] at hx'
    exact hx'.trans hc


def Height (D : ℕ) (k : Fin 8) (b : ℝ) : Prop :=
  Run D (start k) s39 39 b

theorem Height.apply {k : Fin 8} {s r c : ℝ}
    (hh : Height D k b) (hx : Tail D s r c)
    (ht : 1 ≤ t) (hd : 12345 ≤ D)
    (ha : Eligible (first k) ξ A) (h : (quote k : ℝ)/10000 ≤ initial A t) :
    ∃ E a, Frame w41 ξ a E ∧ Track D t s r c E ∧
      (quote k : ℝ)/10000 - b ≤ mass D 6776 t E ∧
      mass D 6776 t E ≤ (quote k : ℝ)/10000 + 1 + b := by
  obtain ⟨B,_,hB,hL,hU⟩ := opening_thin ha h (D:=D) (by omega)
  have hwidth : width₀ + (39:ℕ)/2^100 < 1/2^67 + 1/2^79 := by norm_num [width₀]
  obtain ⟨F,hF,hb⟩ := Run.apply hh hB ht hwidth
  obtain ⟨E,hE,hFE,htr⟩ := hx.apply hF ht hd (by norm_num [width₀])
  rw [hFE] at hb
  change |mass D 6776 t E - forecast D 1560 t [] B| ≤ b at hb
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  exact ⟨E,_,hE,htr,by linarith only [hl,hL],by linarith only [hu,hU]⟩


#print axioms Run.apply
#print axioms Tail.apply
#print axioms Height.apply

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end
