module

public import D37Center

/-! A centered entropy inequality with separate profiles for expansion and
the linear fee. Only the expansion increments have to be positive.
The two decreasing increment densities remain ordered under pooling. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Hinge

open Finset Real
open Center (levels inc inc_sum levels_eq enum ranked ranked_antitone rank_sum rank_pair
  filter_sum abel weighted_log Falling initial adjacent Adj)

structure Cell extends Center.Cell where
  q₂ : ℝ

namespace Cell

def g₂ (x : Cell) := x.q₂ / x.w

def loss (γ β : ℝ) (x : Cell) :=
  x.p * (log x.h - (1-γ)*log x.f - β*(x.g₂-1))

def term (γ β : ℝ) (x : Cell) :=
  x.q * (γ * log x.r + (1-γ) * log (x.w/x.q) - β*(x.g₂-1))

def merge (x y : Cell) : Cell where
  toCell := x.toCell.merge y.toCell
  q₂ := x.q₂+y.q₂

theorem between_g₂ {x y : Cell} (hg : y.g₂ ≤ x.g₂) :
    y.g₂ ≤ (x.merge y).g₂ ∧ (x.merge y).g₂ ≤ x.g₂ := by
  have h := Center.Cell.between x.pw y.pw hg
  unfold g₂ at *
  rw [mul_div_cancel₀ _ x.pw.ne', mul_div_cancel₀ _ y.pw.ne'] at h
  exact h

theorem grow_merge {x y : Cell} (hf : y.f ≤ x.f) (hg : y.g₂ ≤ x.g₂) :
    (x.merge y).p * (x.merge y).g₂ ≤ x.p * x.g₂ + y.p * y.g₂ := by
  change (x.p+y.p)*((x.q₂+y.q₂)/(x.w+y.w)) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ (add_pos x.pw y.pw)]
  have hfg := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)
  have h := mul_nonneg (mul_pos x.pw y.pw).le hfg
  have hfx : x.w * x.f = x.p := mul_div_cancel₀ _ x.pw.ne'
  have hfy : y.w * y.f = y.p := mul_div_cancel₀ _ y.pw.ne'
  have hgx : x.w * x.g₂ = x.q₂ := mul_div_cancel₀ _ x.pw.ne'
  have hgy : y.w * y.g₂ = y.q₂ := mul_div_cancel₀ _ y.pw.ne'
  rw [← hfx, ← hfy, ← hgx, ← hgy]
  linarith only [h]

theorem merge_loss {x y : Cell} {γ β : ℝ} (hg1 : γ ≤ 1) (hb : 0 ≤ β)
    (hf : y.f ≤ x.f) (hg : y.g₂ ≤ x.g₂) (hh : y.h ≤ x.h) (hr : x.r ≤ y.r) :
    loss γ β x + loss γ β y ≤ loss γ β (x.merge y) := by
  have h₁ : x.p * log x.h + y.p * log y.h ≤ (x.merge y).p * log (x.merge y).h :=
    Center.Cell.height_merge (x:=x.toCell) (y:=y.toCell) hr hh
  have h₂ : (x.merge y).p * log (x.merge y).f ≤ x.p * log x.f + y.p * log y.f :=
    Center.Cell.entropy_merge x.toCell y.toCell
  have h₂' := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hg1)
  have h₃ := mul_le_mul_of_nonneg_left (grow_merge hf hg) hb
  have e : (x.merge y).p = x.p+y.p := rfl
  unfold loss
  rw [e] at h₁ h₂' h₃ ⊢
  linarith only [h₁,h₂',h₃]

theorem bound_loss (x : Cell) (γ β : ℝ) :
    loss γ β x ≤ x.r * term γ β x + x.load - x.p := by
  have h := Center.Cell.bound_loss x.toCell γ 0
  unfold Center.Cell.loss Center.Cell.term at h
  simp only [zero_mul, sub_zero] at h
  unfold loss term
  rw [← mul_assoc, show x.r * x.q = x.p from div_mul_cancel₀ _ x.pq.ne']
  rw [← mul_assoc, show x.r * x.q = x.p from div_mul_cancel₀ _ x.pq.ne'] at h
  linarith only [h]

end Cell

#print axioms Cell.merge_loss
#print axioms Cell.bound_loss

section Covariance

variable {ι : Type} [LinearOrder ι]

/-- Weighted covariance is nonnegative for two decreasing densities.
The second density can have either sign. -/
theorem cross_sum (s : Finset ι) (x : ι → Cell) (hs : s.Nonempty)
    (hq : Falling s (fun i => (x i).g)) (hq₂ : Falling s (fun i => (x i).g₂)) :
    (∑ i ∈ s, (x i).q) * ((∑ i ∈ s, (x i).q₂) / ∑ i ∈ s, (x i).w) ≤
       ∑ i ∈ s, (x i).q * (x i).g₂ := by
  have hw := sum_pos (s := s) (fun i _ => (x i).pw) hs
  have pair (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      (x i).q * (x j).q₂ + (x j).q * (x i).q₂ ≤
      (x i).q * (x i).g₂ * (x j).w + (x j).q * (x j).g₂ * (x i).w := by
    have hh : 0 ≤ ((x i).g - (x j).g) * ((x i).g₂ - (x j).g₂) := by
      rcases lt_trichotomy i j with h|h|h
      · exact mul_nonneg (sub_nonneg.mpr (hq i hi j hj h)) (sub_nonneg.mpr (hq₂ i hi j hj h))
      · simp [h]
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hq j hj i hi h))
          (sub_nonpos.mpr (hq₂ j hj i hi h))
    have hu := mul_nonneg (mul_pos (x i).pw (x j).pw).le hh
    have e (k : ι) : (x k).w * (x k).g = (x k).q := mul_div_cancel₀ _ (x k).pw.ne'
    have e₂ (k : ι) : (x k).w * (x k).g₂ = (x k).q₂ := mul_div_cancel₀ _ (x k).pw.ne'
    rw [← e i, ← e j, ← e₂ i, ← e₂ j]
    linarith only [hu]
  have ha := sum_le_sum (s:=s) (fun i hi => sum_le_sum (s:=s) (pair i hi))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at ha
  rw [← mul_div_assoc, div_le_iff₀ hw]
  linarith only [ha]

/-- A local scalar support bound, with beta in natural units. -/
def Supports (γ β W Q Q₂ : ℝ) : Prop :=
  (1-γ) * log W - log Q ≤ β * (Q₂/W-1)

theorem term_nonpos (s : Finset ι) (x : ι → Cell) {γ β : ℝ}
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hb : 0 ≤ β) (hs : s.Nonempty)
    (hqf : Falling s (fun i => (x i).g)) (hqf₂ : Falling s (fun i => (x i).g₂))
    (hp : ∑ i ∈ s, (x i).p ≤ 1)
    (hsup : Supports γ β (∑ i ∈ s, (x i).w) (∑ i ∈ s, (x i).q) (∑ i ∈ s, (x i).q₂)) :
    ∑ i ∈ s, Cell.term γ β (x i) ≤ 0 := by
  let Q := ∑ i ∈ s, (x i).q
  let Q₂ := ∑ i ∈ s, (x i).q₂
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
  change (1-γ)*log W - log Q ≤ β*(Q₂/W-1) at hsup
  have h₃ : Q * (Q₂/W) ≤ ∑ i ∈ s, (x i).q * (x i).g₂ := cross_sum s x hs hqf hqf₂
  have hsum : (∑ i ∈ s, Cell.term γ β (x i)) =
      γ * (∑ i ∈ s, (x i).q * log (x i).r) +
      (1-γ) * (∑ i ∈ s, (x i).q * log ((x i).w/(x i).q)) -
      β * ((∑ i ∈ s, (x i).q * (x i).g₂) - Q) := by
    dsimp only [Q]
    rw [← sum_sub_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by unfold Cell.term; ring)
  rw [hsum]
  linarith only [mul_le_mul_of_nonneg_left h₁ hg,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hg1),
    mul_le_mul_of_nonneg_left h₃ hb, mul_le_mul_of_nonneg_left hsup hq.le]

#print axioms cross_sum
#print axioms term_nonpos

end Covariance

section Compress

variable {ι : Type} [LinearOrder ι]

def join (x : ι → Cell) (i j k : ι) : Cell :=
  if k = j then (x i).merge (x j) else x k

variable {s : Finset ι} {i j : ι} {x : ι → Cell}

theorem join_order (h : Adj s i j) (a : Cell → ℝ)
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

theorem join_sum (h : Adj s i j) (x : ι → Cell) (a : Cell → ℝ) :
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

theorem join_exact_sum (h : Adj s i j) (x : ι → Cell) (a : Cell → ℝ)
    (had : a ((x i).merge (x j)) = a (x i) + a (x j)) :
    ∑ k ∈ s.erase i, a (join x i j k) = ∑ k ∈ s, a (x k) := by
  linarith only [join_sum h x a,had]

theorem join_prefix (h : Adj s i j) (x : ι → Cell) (a : Cell → ℝ)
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
    exact join_exact_sum ht x a had

#print axioms join_prefix

end Compress

section Pool

variable {ι : Type} [LinearOrder ι]

/-- Once the ratios are decreasing, every initial segment has nonpositive
linearized loss, so partial summation bounds the total. -/
theorem direct (s : Finset ι) (x : ι → Cell) {γ β : ℝ}
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hb : 0 ≤ β)
    (hp : ∑ i ∈ s, (x i).p = 1)
    (hH : ∑ i ∈ s, (x i).load ≤ 1)
    (hq : Falling s (fun k => (x k).g))
    (hq₂ : Falling s (fun k => (x k).g₂))
    (hr : Falling s (fun k => (x k).r))
    (hs : ∀ i ∈ s, Supports γ β (∑ k ∈ initial s i, (x k).w)
       (∑ k ∈ initial s i, (x k).q) (∑ k ∈ initial s i, (x k).q₂)) :
    ∑ k ∈ s, Cell.loss γ β (x k) ≤ 0 := by
  have h0 := sum_le_sum (s := s) (fun i _ => Cell.bound_loss (x i) γ β)
  rw [sum_sub_distrib, sum_add_distrib, hp] at h0
  have hpre : ∀ i ∈ s, ∑ j ∈ initial s i, Cell.term γ β (x j) ≤ 0 := by
    intro i hi
    apply term_nonpos (initial s i) x hg hg1 hb
      ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩
      (fun j hj k hk => hq j (mem_filter.mp hj).1 k (mem_filter.mp hk).1)
      (fun j hj k hk => hq₂ j (mem_filter.mp hj).1 k (mem_filter.mp hk).1) _ (hs i hi)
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
    (hq₂ : Falling s (fun k => (x k).g₂))
    (hh : Falling s (fun k => (x k).h))
    (hs : ∀ i ∈ s, Supports γ β (∑ k ∈ initial s i, (x k).w)
       (∑ k ∈ initial s i, (x k).q) (∑ k ∈ initial s i, (x k).q₂)) :
    ∑ k ∈ s, Cell.loss γ β (x k) ≤ 0 := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases hr : Falling s (fun k => (x k).r)
    · exact direct s x hg hg1 hb hp hH hq hq₂ hr hs
    obtain ⟨i,j,ha,hr⟩ := adjacent hr
    have ff := hf i ha.left j ha.right ha.lt
    have qq := hq i ha.left j ha.right ha.lt
    have qq₂ := hq₂ i ha.left j ha.right ha.lt
    have vh := hh i ha.left j ha.right ha.lt
    have h₁ := join_exact_sum ha x (fun z => z.p) rfl
    have h₂ := join_exact_sum ha x (fun z => z.load) (Center.Cell.load_merge _ _)
    have h₃ := join_order ha (x := x) (fun z => z.f) hf (Center.Cell.between_f ff)
    have h₄ := join_order ha (x := x) (fun z => z.g) hq (Center.Cell.between_g qq)
    have h₄' := join_order ha (x := x) Cell.g₂ hq₂ (Cell.between_g₂ qq₂)
    have h₅ := join_order ha (x := x) (fun z => z.h) hh (Center.Cell.between_h vh)
    have h₆ : ∀ k ∈ s.erase i,
        Supports γ β (∑ l ∈ initial (s.erase i) k, (join x i j l).w)
          (∑ l ∈ initial (s.erase i) k, (join x i j l).q)
          (∑ l ∈ initial (s.erase i) k, (join x i j l).q₂) := by
      intro k hk
      rw [join_prefix ha x (fun z => z.w) rfl k hk, join_prefix ha x (fun z => z.q) rfl k hk,
          join_prefix ha x Cell.q₂ rfl k hk]
      exact hs k (mem_erase.mp hk).2
    have hz := ih (s.erase i) (erase_ssubset ha.left)
       (join x i j) (h₁.trans hp) (h₂.le.trans hH) h₃ h₄ h₄' h₅ h₆
    have ha' := join_sum ha x (Cell.loss γ β)
    have hb' := Cell.merge_loss hg1 hb ff qq₂ vh hr.le
    linarith only [hz,ha',hb']

#print axioms pooled

end Pool

section End

theorem sorted_centered {m n : ℕ} {F G : ℕ → ℝ} (p h : Fin m → ℝ)
    {γ β : ℝ} (hp : ∀ i, 0 < p i) (hh : ∀ i, 0 < h i)
    (ap : Antitone p) (ah : Antitone h)
    (hP : ∑ i, p i = 1)
    (hH : (2:ℝ)^n * (∑ i, h i * inc F i.val) ≤ 1)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hb : 0 ≤ β)
    (hf : F 0 = 0)
    (hpos : ∀ j : ℕ, j < m → F j < F (j+1))
    (hdec : ∀ i j : ℕ, i ≤ j → j < m →
        F (j+1) - F j ≤ F (i+1) - F i)
    (hg0 : G 0 = 0)
    (hgdec : ∀ i j : ℕ, i ≤ j → j < m →
        G (j+1) - G j ≤ G (i+1) - G i)
    (hsup : ∀ j : ℕ, 0 < j → j ≤ m →
       (1-γ) * log ((j : ℝ) / 2^n) - log (F j) ≤
         β * log 2 * (G j * 2^n / j - 1)) :
    γ * ((n : ℝ) * log 2 + ∑ i, p i * log (p i)) ≤
      ((∑ i, p i * log (p i)) - ∑ i, p i * log (h i)) +
        β * log 2 * (2^n * (∑ i, p i * inc G i.val) - 1) := by
  let N := (2:ℝ)^n
  have hN : 0 < N := pow_pos (by exact zero_lt_two) _
  have hw := one_div_pos.mpr hN
  let x : Fin m → Cell := fun i =>
    ⟨⟨p i,inc F i.val,1/N,N*h i,hp i,sub_pos.mpr (hpos i.val i.isLt),hw,
      mul_pos hN (hh i)⟩,inc G i.val⟩
  have b0 : 0 ≤ β * log 2 := mul_nonneg hb (Real.log_nonneg (by exact one_le_two))
  have hx : ∑ i, Cell.loss γ (β * log 2) (x i) ≤ 0 := by
    refine pooled univ x hg hg' b0 hP ?_ ?_ ?_ ?_ ?_ ?_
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
      exact div_le_div_of_nonneg_right (hgdec i.val j.val hij.le j.isLt) hw.le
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
      have hqi₂ : (∑ j ∈ initial univ i, (x j).q₂) = G (i.val+1) := by
        rw [cut]
        exact inc_sum hg0 i.isLt
      rw [hwi,hqi,hqi₂]
      unfold Supports
      rw [div_div_eq_mul_div]
      exact hsup (i.val+1) (Nat.succ_pos _) i.isLt
  have hformula (i : Fin m) :
      Cell.loss γ (β * log 2) (x i) =
        (γ * ((n : ℝ) * log 2)) * p i + p i * log (h i) -
         (1-γ) * (p i * log (p i)) -
         β * log 2 * (N * (p i * inc G i.val) - p i) := by
    change p i * (log (N*h i) - (1-γ)*log (p i/(1/N)) -
      β*log 2*(inc G i.val/(1/N)-1)) = _
    rw [div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one, Real.log_mul hN.ne' (hh i).ne',
      Real.log_mul (hp i).ne' hN.ne', show log N = (n : ℝ) * log 2 from Real.log_pow _ _]
    ring
  simp only [hformula,sum_sub_distrib,sum_add_distrib,← mul_sum,hP] at hx
  change γ * _ ≤ _ + β * log 2 * (N * _ - 1)
  linarith only [hx]

#print axioms sorted_centered

end End

section Finish

theorem centered {s : Finset ℤ} {n A B : ℕ} {F G : ℕ → ℝ}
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
    (hg0 : G 0 = 0)
    (hgdec : ∀ i j : ℕ, i ≤ j → j < s.card →
        G (j+1) - G j ≤ G (i+1) - G i)
    (hsup : ∀ j : ℕ, 0 < j → j ≤ s.card →
       (1-γ) * log ((j : ℝ) / 2^n) - log (F j) ≤
         β * log 2 * (G j * 2^n / j - 1)) :
    γ * ((n : ℝ) * log 2 + ∑ i ∈ s, ((u i : ℝ)/P) * log ((u i : ℝ)/P)) ≤
      (∑ i ∈ s, ((u i : ℝ)/P) * (log ((u i : ℝ)/P) - log ((v i : ℝ)/H))) +
        β * log 2 * (2^n * levels s G u A / P - 1) := by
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
  have pa : ∑ i, p i * inc G i.val = levels s G u A / P := by
    rw [levels_eq s G u A (fun i hi => (hu i hi).2) hg0]
    simp only [p,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  have ha : ∑ i, h i * inc F i.val = levels s F v B / H := by
    rw [levels_eq s F v B (fun i hi => (hv i hi).2) hf]
    simp only [h,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  have hs : (2:ℝ)^n * (∑ i, h i * inc F i.val) ≤ 1 := by
    rw [ha,← mul_div_assoc,div_le_iff₀ hh,one_mul]
    exact hH
  have z := sorted_centered p h pp ph ap ah ps hs hg hg' hb hf hpos hdec hg0 hgdec hsup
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

end CollatzLocal.Narrow.DensityRoute.Port.Hinge
end
end
