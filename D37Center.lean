module

public import D37CenterLevel
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Center

open Finset Real

section Base

structure Cell where
  p : ℝ
  q : ℝ
  w : ℝ
  h : ℝ
  pp : 0 < p
  pq : 0 < q
  pw : 0 < w
  ph : 0 < h

namespace Cell

def f (x : Cell) := x.p / x.w
def g (x : Cell) := x.q / x.w
def r (x : Cell) := x.p / x.q
def load (x : Cell) := x.q * x.h

def loss (γ β : ℝ) (x : Cell) :=
  x.p * (log x.h - (1-γ)*log x.f - β*(x.g-1))

def term (γ β : ℝ) (x : Cell) :=
  x.q * (γ * log x.r + (1-γ) * log (x.w/x.q) - β*(x.g-1))

def merge (x y : Cell) : Cell where
  p := x.p+y.p
  q := x.q+y.q
  w := x.w+y.w
  h := (x.load+y.load)/(x.q+y.q)
  pp := add_pos x.pp y.pp
  pq := add_pos x.pq y.pq
  pw := add_pos x.pw y.pw
  ph := div_pos (add_pos (mul_pos x.pq x.ph) (mul_pos y.pq y.ph)) (add_pos x.pq y.pq)

theorem load_merge (x y : Cell) : (merge x y).load = x.load+y.load := by
  change (x.q+y.q) * ((x.load+y.load)/(x.q+y.q)) = _
  exact mul_div_cancel₀ _ (add_pos x.pq y.pq).ne'

theorem between {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hle : y ≤ x) :
    y ≤ (a*x+b*y)/(a+b) ∧ (a*x+b*y)/(a+b) ≤ x := by
  have hd := add_pos ha hb
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hle ha.le]
  · linarith only [mul_le_mul_of_nonneg_left hle hb.le]

theorem between_f {x y : Cell} (hf : y.f ≤ x.f) :
    y.f ≤ (x.merge y).f ∧ (x.merge y).f ≤ x.f := by
  have h := between x.pw y.pw hf
  unfold f at *
  rw [mul_div_cancel₀ _ x.pw.ne', mul_div_cancel₀ _ y.pw.ne'] at h
  exact h

theorem between_g {x y : Cell} (hg : y.g ≤ x.g) :
    y.g ≤ (x.merge y).g ∧ (x.merge y).g ≤ x.g := by
  have h := between x.pw y.pw hg
  unfold g at *
  rw [mul_div_cancel₀ _ x.pw.ne', mul_div_cancel₀ _ y.pw.ne'] at h
  exact h

theorem between_h {x y : Cell} (hh : y.h ≤ x.h) :
    y.h ≤ (x.merge y).h ∧ (x.merge y).h ≤ x.h :=
  between x.pq y.pq hh

theorem tangent {p x a : ℝ} (hp : 0 < p) (hx : 0 < x) (ha : 0 < a) :
    p * log x ≤ p * log a + (p*x-p*a)/a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  have t := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_sub, mul_one, ← mul_div_assoc] at t
  rw [sub_div, mul_div_cancel_right₀ _ ha.ne']
  linarith only [t]

theorem log_pair {p q x y a : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (h : p*x+q*y ≤ (p+q)*a) :
    p * log x + q * log y ≤ (p+q)*log a := by
  have aux := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha.le
  simp only [add_mul, sub_div, add_div] at aux
  have u := tangent hp hx ha
  have v := tangent hq hy ha
  rw [sub_div] at u v
  linarith only [u,v,aux]

theorem entropy_merge (x y : Cell) :
    (x.merge y).p * log (x.merge y).f ≤ x.p * log x.f + y.p * log y.f := by
  let z := x.merge y
  have hu := log_pair x.pp y.pp (div_pos x.pw x.pp) (div_pos y.pw y.pp)
    (div_pos z.pw z.pp) (by
      change _ ≤ z.p * (z.w / z.p)
      rw [mul_div_cancel₀ _ x.pp.ne', mul_div_cancel₀ _ y.pp.ne',
          mul_div_cancel₀ _ z.pp.ne']
      exact le_rfl)
  unfold f
  rw [Real.log_div x.pw.ne' x.pp.ne', Real.log_div y.pw.ne' y.pp.ne',
      Real.log_div z.pw.ne' z.pp.ne'] at hu
  change z.p * log (z.p / z.w) ≤ _
  rw [Real.log_div x.pp.ne' x.pw.ne', Real.log_div y.pp.ne' y.pw.ne',
      Real.log_div z.pp.ne' z.pw.ne']
  change _ ≤ z.p * _ at hu
  linarith only [hu]

theorem grow_merge {x y : Cell} (hf : y.f ≤ x.f) (hg : y.g ≤ x.g) :
    (x.merge y).p * (x.merge y).g ≤ x.p * x.g + y.p * y.g := by
  change (x.p+y.p)*((x.q+y.q)/(x.w+y.w)) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ (add_pos x.pw y.pw)]
  have hfg := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)
  have h := mul_nonneg (mul_pos x.pw y.pw).le hfg
  have hfx : x.w * x.f = x.p := mul_div_cancel₀ _ x.pw.ne'
  have hfy : y.w * y.f = y.p := mul_div_cancel₀ _ y.pw.ne'
  have hgx : x.w * x.g = x.q := mul_div_cancel₀ _ x.pw.ne'
  have hgy : y.w * y.g = y.q := mul_div_cancel₀ _ y.pw.ne'
  rw [← hfx, ← hfy, ← hgx, ← hgy]
  linarith only [h]

theorem height_merge {x y : Cell} (hr : x.r ≤ y.r) (hh : y.h ≤ x.h) :
    x.p * log x.h + y.p * log y.h ≤ (x.merge y).p * log (x.merge y).h := by
  refine log_pair x.pp y.pp x.ph y.ph (x.merge y).ph ?_
  change _ ≤ (x.p+y.p)*((x.q*x.h+y.q*y.h)/(x.q+y.q))
  rw [← mul_div_assoc, le_div_iff₀ (add_pos x.pq y.pq)]
  have h := (div_le_div_iff₀ x.pq y.pq).mp hr
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)]

theorem merge_loss {x y : Cell} {γ β : ℝ} (hg1 : γ ≤ 1) (hb : 0 ≤ β)
    (hf : y.f ≤ x.f) (hg : y.g ≤ x.g) (hh : y.h ≤ x.h) (hr : x.r ≤ y.r) :
    loss γ β x + loss γ β y ≤ loss γ β (x.merge y) := by
  have h₁ := height_merge hr hh
  have h₂ := mul_le_mul_of_nonneg_left (entropy_merge x y) (sub_nonneg.mpr hg1)
  have h₃ := mul_le_mul_of_nonneg_left (grow_merge hf hg) hb
  have e : (x.merge y).p = x.p+y.p := rfl
  unfold loss
  rw [e] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem bound_loss (x : Cell) (γ β : ℝ) :
    loss γ β x ≤ x.r * term γ β x + x.load - x.p := by
  have hr : 0 < x.r := div_pos x.pp x.pq
  have z := tangent x.pp x.ph hr
  rw [sub_div, mul_div_cancel_right₀ _ hr.ne', div_eq_mul_inv,
    show x.r⁻¹ = x.q/x.p from inv_div _ _, ← mul_div_assoc] at z
  have eq : x.p*x.h*x.q/x.p = x.q*x.h := by
    field_simp [x.pp.ne']
  rw [eq] at z
  have hid : log x.r - log (x.w / x.q) = log x.f := by
    unfold r f
    rw [Real.log_div x.pp.ne' x.pq.ne', Real.log_div x.pw.ne' x.pq.ne',
      Real.log_div x.pp.ne' x.pw.ne']
    ring
  unfold loss term load
  rw [← mul_assoc, show x.r * x.q = x.p from div_mul_cancel₀ _ x.pq.ne']
  rw [← hid]
  linarith only [z]

end Cell
#print axioms Cell.merge_loss
#print axioms Cell.bound_loss

end Base

section Slope

variable {ι : Type}

/-- Partial summation against a decreasing nonnegative weight. -/
theorem abel [LinearOrder ι] (s : Finset ι) (f a : ι → ℝ)
    (hp : ∀ i ∈ s, ∑ j ∈ s.filter (· ≤ i), f j ≤ 0)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ i ∈ s, ∀ j ∈ s, i < j → a j ≤ a i) :
    ∑ i ∈ s, a i * f i ≤ 0 := by
  induction s using Finset.induction_on_max generalizing a with
  | empty => simp
  | insert z s hz ih =>
    have hn : z ∉ s := fun h => (lt_irrefl z) (hz z h)
    have hf : (insert z s).filter (· ≤ z) = insert z s := by
      apply filter_true_of_mem
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact le_rfl
      exact (hz i hi).le
    have hm := hp z (mem_insert_self z s)
    rw [hf] at hm
    have ht := mul_nonpos_of_nonneg_of_nonpos (ha z (mem_insert_self z s)) hm
    have hs := ih (fun i => a i-a z) (by
      intro i hi
      have h := hp i (mem_insert_of_mem hi)
      rw [filter_insert, ite_eq_right (not_le.mpr (hz i hi))] at h
      exact h) (by
      intro i hi
      exact sub_nonneg.mpr (hd i (mem_insert_of_mem hi) z (mem_insert_self z s) (hz i hi))) (by
      intro i hi j hj h
      linarith only [hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) h])
    simp only [sub_mul, sum_sub_distrib, ← mul_sum] at hs
    rw [sum_insert hn] at ht ⊢
    linarith only [hs,ht]

theorem weighted_log (s : Finset ι) (q x : ι → ℝ) (v : ℝ)
    (hq : ∀ i ∈ s, 0 < q i) (hx : ∀ i ∈ s, 0 < x i) (hv : 0 < v)
    (hs : ∑ i ∈ s, q i * x i ≤ (∑ i ∈ s, q i) * v) :
    ∑ i ∈ s, q i * log (x i) ≤ (∑ i ∈ s, q i) * log v := by
  have h := sum_le_sum (s := s) fun i hi => Cell.tangent (hq i hi) (hx i hi) hv
  simp only [div_eq_mul_inv, sum_add_distrib, sum_sub_distrib, ← sum_mul] at h
  have hz := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (inv_nonneg.mpr hv.le)
  linarith only [h,hz]

theorem square_sum (s : Finset ι) (x : ι → Cell) (hs : s.Nonempty) :
    (∑ i ∈ s, (x i).q) * ((∑ i ∈ s, (x i).q) / ∑ i ∈ s, (x i).w) ≤
       ∑ i ∈ s, (x i).q * (x i).g := by
  let t := (∑ i ∈ s, (x i).q) / ∑ i ∈ s, (x i).w
  have hw := sum_pos (s := s) (fun i _ => (x i).pw) hs
  have htw : t * (∑ i ∈ s, (x i).w) = ∑ i ∈ s, (x i).q := div_mul_cancel₀ _ hw.ne'
  have h := sum_le_sum (s := s) (fun i _ =>
      show (2*t)*(x i).q - (t*t)*(x i).w ≤ (x i).q * (x i).g by
        unfold Cell.g
        rw [← mul_div_assoc (x i).q (x i).q (x i).w, le_div_iff₀ (x i).pw]
        linarith only [sq_nonneg ((x i).q - t * (x i).w)])
  simp only [sum_sub_distrib, ← mul_sum] at h
  rw [mul_assoc t t, htw] at h
  change (∑ i ∈ s, (x i).q) * t ≤ _
  linarith only [h]

/-- A local scalar support bound, with beta in natural units. -/
def Supports (γ β W Q : ℝ) : Prop :=
  (1-γ) * log W - log Q ≤ β * (Q/W-1)

theorem term_nonpos (s : Finset ι) (x : ι → Cell) {γ β : ℝ}
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hb : 0 ≤ β) (hs : s.Nonempty)
    (hp : ∑ i ∈ s, (x i).p ≤ 1)
    (hsup : Supports γ β (∑ i ∈ s, (x i).w) (∑ i ∈ s, (x i).q)) :
    ∑ i ∈ s, Cell.term γ β (x i) ≤ 0 := by
  let Q := ∑ i ∈ s, (x i).q
  let W := ∑ i ∈ s, (x i).w
  have hq : 0 < Q := sum_pos (fun i _ => (x i).pq) hs
  have hw : 0 < W := sum_pos (fun i _ => (x i).pw) hs
  have h₁ : ∑ i ∈ s, (x i).q * log (x i).r ≤ Q * log (1/Q) := by
    refine weighted_log s _ _ _ (fun i _ => (x i).pq)
      (fun i _ => div_pos (x i).pp (x i).pq) (div_pos one_pos hq) ?_
    change _ ≤ Q * (1/Q)
    rw [mul_div_cancel₀ _ hq.ne']
    exact (sum_congr rfl fun i _ => mul_div_cancel₀ _ (x i).pq.ne').le.trans hp
  have h₂ : ∑ i ∈ s, (x i).q * log ((x i).w/(x i).q) ≤ Q * log (W/Q) := by
    refine weighted_log s _ _ _ (fun i _ => (x i).pq)
      (fun i _ => div_pos (x i).pw (x i).pq) (div_pos hw hq) ?_
    change _ ≤ Q * (W/Q)
    rw [mul_div_cancel₀ _ hq.ne']
    exact (sum_congr rfl fun i _ => mul_div_cancel₀ _ (x i).pq.ne').le
  rw [Real.log_div one_ne_zero hq.ne', Real.log_one] at h₁
  rw [Real.log_div hw.ne' hq.ne'] at h₂
  change (1-γ)*log W - log Q ≤ β*(Q/W-1) at hsup
  have h₃ : Q * (Q/W) ≤ ∑ i ∈ s, (x i).q * (x i).g := square_sum s x hs
  have hsum : (∑ i ∈ s, Cell.term γ β (x i)) =
      γ * (∑ i ∈ s, (x i).q * log (x i).r) +
      (1-γ) * (∑ i ∈ s, (x i).q * log ((x i).w/(x i).q)) -
      β * ((∑ i ∈ s, (x i).q * (x i).g) - Q) := by
    dsimp only [Q]
    rw [← sum_sub_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by unfold Cell.term; ring)
  rw [hsum]
  linarith only [mul_le_mul_of_nonneg_left h₁ hg,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hg1),
    mul_le_mul_of_nonneg_left h₃ hb, mul_le_mul_of_nonneg_left hsup hq.le]

#print axioms abel
#print axioms term_nonpos

end Slope

section Compress

variable {ι : Type} [LinearOrder ι]

def initial (s : Finset ι) (k : ι) := s.filter (· ≤ k)

def Falling (s : Finset ι) (u : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → u j ≤ u i

structure Adj (s : Finset ι) (i j : ι) : Prop where
  left : i ∈ s
  right : j ∈ s
  lt : i < j
  gap : ∀ k ∈ s, i < k → j ≤ k

theorem adjacent {s : Finset ι} {u : ι → ℝ} (hbad : ¬Falling s u) :
    ∃ i j, Adj s i j ∧ u i < u j := by
  unfold Falling at hbad
  push Not at hbad
  obtain ⟨a,ha,b,hb,hab,h⟩ := hbad
  let t := s.filter (fun k => a < k ∧ u a < u k)
  have ht : t.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hab,h⟩⟩
  let j := t.min' ht
  obtain ⟨hj,haj,huj⟩ := mem_filter.mp (show j ∈ t from min'_mem t ht)
  let v := s.filter (· < j)
  have hv : v.Nonempty := ⟨a,mem_filter.mpr ⟨ha,haj⟩⟩
  let i := v.max' hv
  obtain ⟨hi,hij⟩ := mem_filter.mp (show i ∈ v from max'_mem v hv)
  have hai : a ≤ i := le_max' v a (mem_filter.mpr ⟨ha,haj⟩)
  refine ⟨i,j,⟨hi,hj,hij,?_⟩,?_⟩
  · intro k hk hik
    by_contra! hkj
    exact hik.not_ge (le_max' v k (mem_filter.mpr ⟨hk,hkj⟩))
  · apply lt_of_le_of_lt _ huj
    by_contra! hai'
    have hlt := lt_of_le_of_ne hai (fun e => hai'.ne (congrArg u e))
    exact hij.not_ge (min'_le t i (mem_filter.mpr ⟨hi,hlt,hai'⟩))

def join (x : ι → Cell) (i j k : ι) : Cell :=
  if k = j then (x i).merge (x j) else x k

variable {s : Finset ι} {i j : ι} {x : ι → Cell}

theorem Adj.order (h : Adj s i j) (a : Cell → ℝ)
    (ha : Falling s (fun k => a (x k)))
    (hh : a (x j) ≤ a ((x i).merge (x j)) ∧ a ((x i).merge (x j)) ≤ a (x i)) :
    Falling (s.erase i) (fun k => a (join x i j k)) := by
  intro p hp q hq hpq
  obtain ⟨hpi,hp⟩ := mem_erase.mp hp
  obtain ⟨_,hq⟩ := mem_erase.mp hq
  by_cases hqj : q = j
  · subst q
    have hpi' : p < i := lt_of_not_ge (fun e =>
      hpq.not_ge (h.gap p hp (lt_of_le_of_ne e (Ne.symm hpi))))
    simp only [join, ite_eq_right hpq.ne]
    exact hh.2.trans (ha p hp i h.left hpi')
  · by_cases hpj : p = j
    · subst p
      simp only [join, ite_eq_right hqj]
      exact (ha j h.right q hq hpq).trans hh.1
    · simp only [join, ite_eq_right hpj, ite_eq_right hqj]
      exact ha p hp q hq hpq

theorem Adj.sum (h : Adj s i j) (x : ι → Cell) (a : Cell → ℝ) :
    (∑ k ∈ s.erase i, a (join x i j k)) + a (x i) + a (x j) =
       (∑ k ∈ s, a (x k)) + a ((x i).merge (x j)) := by
  have hj : j ∈ s.erase i := mem_erase.mpr ⟨h.lt.ne',h.right⟩
  have rem : (∑ k ∈ (s.erase i).erase j, a (join x i j k)) =
      ∑ k ∈ (s.erase i).erase j, a (x k) :=
    sum_congr rfl fun k hk => by rw [join, ite_eq_right (mem_erase.mp hk).1]
  rw [← add_sum_erase _ (fun k => a (join x i j k)) hj,
    ← add_sum_erase s (fun k => a (x k)) h.left,
    ← add_sum_erase _ (fun k => a (x k)) hj, rem]
  rw [join,ite_eq_left rfl]
  ring

theorem Adj.exact_sum (h : Adj s i j) (x : ι → Cell) (a : Cell → ℝ)
    (had : a ((x i).merge (x j)) = a (x i) + a (x j)) :
    ∑ k ∈ s.erase i, a (join x i j k) = ∑ k ∈ s, a (x k) := by
  linarith only [h.sum x a,had]

theorem Adj.prefix (h : Adj s i j) (x : ι → Cell) (a : Cell → ℝ)
    (had : a ((x i).merge (x j)) = a (x i) + a (x j)) (k : ι) (hk : k ∈ s.erase i) :
    ∑ l ∈ initial (s.erase i) k, a (join x i j l) =
      ∑ l ∈ initial s k, a (x l) := by
  unfold initial
  rw [filter_erase]
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  rcases lt_or_gt_of_ne hki with hki'|hik
  · have hnot : i ∉ s.filter (· ≤ k) := fun hi => hki'.not_ge (mem_filter.mp hi).2
    rw [erase_eq_of_notMem hnot]
    refine sum_congr rfl ?_
    intro l hl
    rw [join, ite_eq_right ((mem_filter.mp hl).2.trans_lt (hki'.trans h.lt)).ne]
  · have ht : Adj (s.filter (· ≤ k)) i j :=
      ⟨mem_filter.mpr ⟨h.left,hik.le⟩,mem_filter.mpr ⟨h.right,h.gap k hk hik⟩,
       h.lt,fun l hl => h.gap l (mem_filter.mp hl).1⟩
    exact ht.exact_sum x a had

#print axioms adjacent
#print axioms Adj.prefix

end Compress

section Pool

variable {ι : Type} [LinearOrder ι]

/-- Once the ratios are decreasing, every initial segment has nonpositive
linearized loss, so partial summation bounds the total. -/
theorem direct (s : Finset ι) (x : ι → Cell) {γ β : ℝ}
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hb : 0 ≤ β)
    (hp : ∑ i ∈ s, (x i).p = 1)
    (hH : ∑ i ∈ s, (x i).load ≤ 1)
    (hr : Falling s (fun k => (x k).r))
    (hs : ∀ i ∈ s, Supports γ β (∑ k ∈ initial s i, (x k).w)
       (∑ k ∈ initial s i, (x k).q)) :
    ∑ k ∈ s, Cell.loss γ β (x k) ≤ 0 := by
  have h0 := sum_le_sum (s := s) (fun i _ => Cell.bound_loss (x i) γ β)
  rw [sum_sub_distrib, sum_add_distrib, hp] at h0
  have hpre : ∀ i ∈ s, ∑ j ∈ initial s i, Cell.term γ β (x j) ≤ 0 := by
    intro i hi
    apply term_nonpos (initial s i) x hg hg1 hb
      ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩ _ (hs i hi)
    rw [← hp]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => (x j).pp.le)
  have h1 := abel s (fun k => Cell.term γ β (x k)) (fun k => (x k).r)
    hpre (fun k _ => (div_pos (x k).pp (x k).pq).le) hr
  linarith only [h0,h1,hH]

/-- Finite decreasing densities with arbitrary cell widths and positive expansion
increments. Adjacent inverted ratios can be pooled with no loss. -/
theorem pooled (s : Finset ι) (x : ι → Cell) {γ β : ℝ}
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hb : 0 ≤ β)
    (hp : ∑ i ∈ s, (x i).p = 1)
    (hH : ∑ i ∈ s, (x i).load ≤ 1)
    (hf : Falling s (fun k => (x k).f))
    (hq : Falling s (fun k => (x k).g))
    (hh : Falling s (fun k => (x k).h))
    (hs : ∀ i ∈ s, Supports γ β (∑ k ∈ initial s i, (x k).w)
       (∑ k ∈ initial s i, (x k).q)) :
    ∑ k ∈ s, Cell.loss γ β (x k) ≤ 0 := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases hr : Falling s (fun k => (x k).r)
    · exact direct s x hg hg1 hb hp hH hr hs
    obtain ⟨i,j,ha,hr⟩ := adjacent hr
    have ff := hf i ha.left j ha.right ha.lt
    have qq := hq i ha.left j ha.right ha.lt
    have vh := hh i ha.left j ha.right ha.lt
    have h₁ := ha.exact_sum x Cell.p rfl
    have h₂ := ha.exact_sum x Cell.load (Cell.load_merge _ _)
    have h₃ := ha.order (x := x) Cell.f hf (Cell.between_f ff)
    have h₄ := ha.order (x := x) Cell.g hq (Cell.between_g qq)
    have h₅ := ha.order (x := x) Cell.h hh (Cell.between_h vh)
    have h₆ : ∀ k ∈ s.erase i,
        Supports γ β (∑ l ∈ initial (s.erase i) k, (join x i j l).w)
          (∑ l ∈ initial (s.erase i) k, (join x i j l).q) := by
      intro k hk
      rw [ha.prefix x Cell.w rfl k hk, ha.prefix x Cell.q rfl k hk]
      exact hs k (mem_erase.mp hk).2
    have hz := ih (s.erase i) (erase_ssubset ha.left)
       (join x i j) (h₁.trans hp) (h₂.le.trans hH) h₃ h₄ h₅ h₆
    have ha' := ha.sum x (Cell.loss γ β)
    have hb' := Cell.merge_loss hg1 hb ff qq vh hr.le
    linarith only [hz,ha',hb']

#print axioms pooled

end Pool

section Ordering

def enum (s : Finset ℤ) (u : ℤ → ℕ) : Fin s.card ≃ ↥s :=
  (Tuple.sort (fun i => OrderDual.toDual (u (s.orderIsoOfFin rfl i)))).trans
    (s.orderIsoOfFin rfl).toEquiv

def ranked (s : Finset ℤ) (u : ℤ → ℕ) (i : Fin s.card) := u (enum s u i)

theorem ranked_antitone (s : Finset ℤ) (u : ℤ → ℕ) : Antitone (ranked s u) := by
  intro i j hij
  exact Tuple.monotone_sort (fun l => OrderDual.toDual (u (s.orderIsoOfFin rfl l))) hij

theorem rank_sum (s : Finset ℤ) (u : ℤ → ℕ) (f : ℤ → ℝ) :
    (∑ i : Fin s.card, f (enum s u i)) = ∑ i ∈ s, f i := by
  exact ((enum s u).sum_comp (fun i : ↥s => f i)).trans (Finset.sum_attach s f)

theorem rank_card (s : Finset ℤ) (u : ℤ → ℕ) (t : ℕ) :
    (univ.filter (fun i : Fin s.card => t < ranked s u i)).card =
    (s.filter (fun i => t < u i)).card := by
  refine card_bij (fun i _ => (enum s u i : ℤ)) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨(enum s u i).property,(mem_filter.mp hi).2⟩
  · intro i _ j _ he
    exact (enum s u).injective (Subtype.ext he)
  · intro k hk
    obtain ⟨hk,hu⟩ := mem_filter.mp hk
    obtain ⟨i,hi⟩ := (enum s u).surjective ⟨k,hk⟩
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,congrArg Subtype.val hi⟩
    unfold ranked
    rw [hi]
    exact hu

theorem filter_sum {m j : ℕ} (hj : j ≤ m) (f : ℕ → ℝ) :
    (∑ i ∈ univ.filter (fun i : Fin m => i.val < j), f i.val) =
       ∑ i ∈ range j, f i := by
  refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ k _ he
    exact Fin.ext he
  · intro k hk
    have h := mem_range.mp hk
    exact ⟨⟨k,h.trans_le hj⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

def inc (F : ℕ → ℝ) (j : ℕ) := F (j+1) - F j

theorem inc_sum {F : ℕ → ℝ} (hf : F 0 = 0) {m j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ univ.filter (fun i : Fin m => i.val < j), inc F i.val) = F j := by
  rw [filter_sum hj (inc F)]
  unfold inc
  rw [sum_range_sub F, hf, sub_zero]

theorem levels_eq (s : Finset ℤ) (F : ℕ → ℝ) (u : ℤ → ℕ) (m : ℕ)
    (hu : ∀ i ∈ s, u i ≤ m) (hf : F 0 = 0) :
    levels s F u m = ∑ i : Fin s.card, (ranked s u i : ℝ) * inc F i.val := by
  have aux (t : ℕ) :
      F (s.filter fun i => t < u i).card =
        ∑ i : Fin s.card, if t < ranked s u i then inc F i.val else 0 := by
    rw [← rank_card, ← sum_filter, ← inc_sum hf
      (m := s.card) (j := (univ.filter (fun i : Fin s.card => t < ranked s u i)).card)
      (by simpa using card_filter_le (univ : Finset (Fin s.card)) (fun i => t < ranked s u i))]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact Tuple.lt_card_gt_iff_apply_gt_of_antitone (ranked_antitone s u)
  unfold levels
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_filter]
  have eq : (range m).filter (fun t => t < ranked s u i) = range (ranked s u i) := by
    ext t
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (hu _ (enum s u i).property)
  rw [eq, sum_const, card_range, nsmul_eq_mul]

theorem rank_pair (s : Finset ℤ) (u v : ℤ → ℕ) (f g : ℕ → ℝ)
    (hf : Antitone (fun i => f (ranked s u i)))
    (hg : Antitone (fun i => g (ranked s v i))) :
    (∑ i ∈ s, f (u i) * g (v i)) ≤
      ∑ i : Fin s.card, f (ranked s u i) * g (ranked s v i) := by
  rw [← rank_sum s u (fun i => f (u i)*g (v i))]
  have h := (hf.monovary hg).sum_mul_comp_perm_le_sum_mul
    (σ := (enum s u).trans (enum s v).symm)
  simpa only [ranked, Equiv.trans_apply, Equiv.apply_symm_apply] using h

#print axioms rank_pair
#print axioms levels_eq

end Ordering

section End

theorem sorted_centered {m n : ℕ} {F : ℕ → ℝ} (p h : Fin m → ℝ)
    {γ β : ℝ} (hp : ∀ i, 0 < p i) (hh : ∀ i, 0 < h i)
    (ap : Antitone p) (ah : Antitone h)
    (hP : ∑ i, p i = 1)
    (hH : (2:ℝ)^n * (∑ i, h i * inc F i.val) ≤ 1)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hb : 0 ≤ β)
    (hf : F 0 = 0)
    (hpos : ∀ j : ℕ, j < m → F j < F (j+1))
    (hdec : ∀ i j : ℕ, i ≤ j → j < m →
        F (j+1) - F j ≤ F (i+1) - F i)
    (hsup : ∀ j : ℕ, 0 < j → j ≤ m →
       (1-γ) * log ((j : ℝ) / 2^n) - log (F j) ≤
         β * log 2 * (F j * 2^n / j - 1)) :
    γ * ((n : ℝ) * log 2 + ∑ i, p i * log (p i)) ≤
      ((∑ i, p i * log (p i)) - ∑ i, p i * log (h i)) +
        β * log 2 * (2^n * (∑ i, p i * inc F i.val) - 1) := by
  let N := (2:ℝ)^n
  have hN : 0 < N := pow_pos (by exact zero_lt_two) _
  have hw := one_div_pos.mpr hN
  let x : Fin m → Cell := fun i =>
    ⟨p i,inc F i.val,1/N,N*h i,hp i,sub_pos.mpr (hpos i.val i.isLt),hw,
      mul_pos hN (hh i)⟩
  have b0 : 0 ≤ β * log 2 := mul_nonneg hb (Real.log_nonneg (by exact one_le_two))
  have hx : ∑ i, Cell.loss γ (β * log 2) (x i) ≤ 0 := by
    refine pooled univ x hg hg' b0 hP ?_ ?_ ?_ ?_ ?_
    · refine le_trans (le_of_eq ?_) hH
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => by
        change inc F i.val * (N * h i) = N * (h i * inc F i.val)
        ring)
    · intro i _ j _ hij
      exact div_le_div_of_nonneg_right (ap hij.le) hw.le
    · intro i _ j _ hij
      exact div_le_div_of_nonneg_right (hdec i.val j.val hij.le j.isLt) hw.le
    · intro i _ j _ hij
      exact mul_le_mul_of_nonneg_left (ah hij.le) hN.le
    · intro i _
      have cut : initial univ i =
          univ.filter (fun j : Fin m => j.val < i.val + 1) := by
        ext j
        simp only [initial,mem_filter,mem_univ,true_and, Nat.lt_succ_iff]
        exact Iff.rfl
      have hwi : (∑ j ∈ initial univ i, (x j).w) = ((i.val+1:ℕ):ℝ)/N := by
        rw [cut]
        change (∑ _ ∈ univ.filter (fun j : Fin m => j.val < i.val + 1), (1:ℝ)/N) = _
        rw [filter_sum (m := m) (j := i.val+1) i.isLt (fun _ => (1:ℝ)/N)]
        rw [sum_const,card_range,nsmul_eq_mul,mul_one_div]
      have hqi : (∑ j ∈ initial univ i, (x j).q) = F (i.val+1) := by
        rw [cut]
        exact inc_sum hf i.isLt
      rw [hwi,hqi]
      unfold Supports
      rw [div_div_eq_mul_div]
      exact hsup (i.val+1) (Nat.succ_pos _) i.isLt
  have hformula (i : Fin m) :
      Cell.loss γ (β * log 2) (x i) =
        (γ * ((n : ℝ) * log 2)) * p i + p i * log (h i) -
         (1-γ) * (p i * log (p i)) -
         β * log 2 * (N * (p i * inc F i.val) - p i) := by
    change p i * (log (N*h i) - (1-γ)*log (p i/(1/N)) -
      β*log 2*(inc F i.val/(1/N)-1)) = _
    rw [div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one, Real.log_mul hN.ne' (hh i).ne',
      Real.log_mul (hp i).ne' hN.ne', show log N = (n : ℝ) * log 2 from Real.log_pow _ _]
    ring
  simp only [hformula,sum_sub_distrib,sum_add_distrib,← mul_sum,hP] at hx
  change γ * _ ≤ _ + β * log 2 * (N * _ - 1)
  linarith only [hx]

#print axioms sorted_centered

end End

section Finish

theorem centered {s : Finset ℤ} {n A B : ℕ} {F : ℕ → ℝ}
    {u v : ℤ → ℕ} {P H γ β : ℝ}
    (hu : ∀ i ∈ s, 0 < u i ∧ u i ≤ A)
    (hv : ∀ i ∈ s, 0 < v i ∧ v i ≤ B)
    (hp : 0 < P) (hh : 0 < H) (hP : ∑ i ∈ s, (u i : ℝ) = P)
    (hH : (2:ℝ)^n * levels s F v B ≤ H)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hb : 0 ≤ β)
    (hf : F 0 = 0)
    (hpos : ∀ j : ℕ, j < s.card → F j < F (j+1))
    (hdec : ∀ i j : ℕ, i ≤ j → j < s.card →
        F (j+1) - F j ≤ F (i+1) - F i)
    (hsup : ∀ j : ℕ, 0 < j → j ≤ s.card →
       (1-γ) * log ((j : ℝ) / 2^n) - log (F j) ≤
         β * log 2 * (F j * 2^n / j - 1)) :
    γ * ((n : ℝ) * log 2 + ∑ i ∈ s, ((u i : ℝ)/P) * log ((u i : ℝ)/P)) ≤
      (∑ i ∈ s, ((u i : ℝ)/P) * (log ((u i : ℝ)/P) - log ((v i : ℝ)/H))) +
        β * log 2 * (2^n * levels s F u A / P - 1) := by
  let p : Fin s.card → ℝ := fun i => (ranked s u i : ℝ)/P
  let h : Fin s.card → ℝ := fun i => (ranked s v i : ℝ)/H
  have pp (i : Fin s.card) : 0 < p i :=
    div_pos (Nat.cast_pos.mpr (hu _ (enum s u i).property).1) hp
  have ph (i : Fin s.card) : 0 < h i :=
    div_pos (Nat.cast_pos.mpr (hv _ (enum s v i).property).1) hh
  have ap : Antitone p := fun _ _ e => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (ranked_antitone s u e)) hp.le
  have ah : Antitone h := fun _ _ e => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (ranked_antitone s v e)) hh.le
  have ps : ∑ i, p i = 1 := by
    have he : ∑ i, (ranked s u i : ℝ) = P :=
      (rank_sum s u (fun j => (u j : ℝ))).trans hP
    simp only [p,div_eq_mul_inv,← sum_mul,he,mul_inv_cancel₀ hp.ne']
  have pa : ∑ i, p i * inc F i.val = levels s F u A / P := by
    rw [levels_eq s F u A (fun i hi => (hu i hi).2) hf]
    simp only [p,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  have ha : ∑ i, h i * inc F i.val = levels s F v B / H := by
    rw [levels_eq s F v B (fun i hi => (hv i hi).2) hf]
    simp only [h,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  have hs : (2:ℝ)^n * (∑ i, h i * inc F i.val) ≤ 1 := by
    rw [ha,← mul_div_assoc,div_le_iff₀ hh,one_mul]
    exact hH
  have z := sorted_centered p h pp ph ap ah ps hs hg hg' hb hf hpos hdec hsup
  have pd : (∑ i ∈ s, ((u i : ℝ)/P) * log ((u i : ℝ)/P)) =
      ∑ i, p i * log (p i) :=
    (rank_sum s u (fun i => ((u i : ℝ)/P) * log ((u i : ℝ)/P))).symm
  have al : Antitone (fun i => log (h i)) := fun _ j e =>
    Real.log_le_log (ph j) (ah e)
  have hd : (∑ i ∈ s, ((u i : ℝ)/P) * log ((v i : ℝ)/H)) ≤
      ∑ i, p i * log (h i) :=
    rank_pair s u v (fun i => (i : ℝ)/P) (fun i => log ((i : ℝ)/H)) ap al
  simp only [mul_sub,sum_sub_distrib,pd]
  rw [pa,← mul_div_assoc] at z
  linarith only [hd,z]

#print axioms centered

end Finish

end CollatzLocal.Narrow.DensityRoute.Port.Center
end
end
