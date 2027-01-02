module
public import FanSeedRiseJudge
public import D37Profile

/-! Mass and changes of normalization on the same stored pages.
The two profiles compared at a switch differ by one trit. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise
open Finset Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000
set_option exponentiation.threshold 500000

variable {c d : Config} {W V : ℕ → ℕ} {s x w t k a b u : ℕ}

theorem sum_digits {x n : ℕ} (h : x < base^n) :
    x % (base-1) ≤ ∑ i ∈ range n, digit x i := by
  have hm (k : ℕ) :
      vec k (digit x) ≡ (∑ i ∈ range k, digit x i) [MOD base-1] := by
    induction k with
    | zero => simp [vec,Nat.ModEq]
    | succ k ih =>
      rw [vec_last,sum_range_succ]
      have hb : base ≡ 1 [MOD base-1] := by decide +kernel
      have he := hb.pow k
      rw [one_pow] at he
      exact ih.add (by simpa only [one_mul] using he.mul_right (digit x k))
  have hh := hm n
  rw [vec_digit h] at hh
  exact Nat.le_trans (Nat.le_of_eq hh) (Nat.mod_le ..)

theorem cash_sum (W : ℕ → ℕ) (n : ℕ) :
    cash W 0 n = ∑ j ∈ range n, credit W j := by
  induction n with
  | zero => simp [cash]
  | succ n ih => rw [cash,zero_add,ih,sum_range_succ]

theorem split_sum (f : ℕ → ℕ) (hs : 0<s) (n : ℕ) :
    ∑ i ∈ range s, ∑ j ∈ range n, f (i+s*j) =
    ∑ t ∈ range (s*n), f t := by
  trans ∑ v ∈ range s ×ˢ range n, f (v.1+s*v.2)
  · rw [sum_product]
  refine sum_bij (fun v _ => v.1+s*v.2) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hi,hj⟩ := mem_product.mp hv
    apply mem_range.mpr
    have hh := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (mem_range.mp hj))
    rw [Nat.mul_succ] at hh
    have := mem_range.mp hi
    omega
  · intro v hv y hy e
    have hi := mem_range.mp (mem_product.mp hv).1
    have hj := mem_range.mp (mem_product.mp hy).1
    have he := congrArg (·%s) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at he
    rw [he] at e
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel e))
  · intro z hz
    exact ⟨(z%s,z/s),mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hs),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr ((mem_range.mp hz).trans_eq
          (Nat.mul_comm _ _)))⟩,Nat.mod_add_div z s⟩
  · intros
    rfl

namespace Pages
variable (p : Pages c s W)

include p
theorem same (i : ℕ) (hi : i<s) (j : ℕ) (hj : j<N) :
    raw c (expand s W) (i+s*j) = digit (W i) j := by
  rw [p.read_raw, Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,Nat.add_zero,Nat.mod_eq_of_lt hj]

theorem total (h : c.total ≤ cash W 0 s) : HasTotal c (expand s W) := by
  unfold HasTotal
  rw [p.stride,← split_sum _ p.pos N]
  rw [cash_sum] at h
  refine h.trans (sum_le_sum fun i hi => ?_)
  rw [mem_range] at hi
  have he (j : ℕ) : (i+s*j)%3=i%3 := by simp [Nat.add_mod,Nat.mul_mod,p.triple]
  unfold credit
  split
  · exact Nat.zero_le _
  next hu =>
    have h0 := (size_eq p.suit p.range (p.within i hi hu)).1
    refine (sum_digits h0).trans_eq (sum_congr rfl fun j hj => ?_)
    rw [he,ite_eq_right hu,val_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ p.pos,Nat.div_eq_of_lt hi,Nat.zero_add]

theorem compare_unit (q : Pages d t V) (ht : s=3*t)
    (hu : d.vmax*u < high) (hw : c.vmax*w < high) (hi : x<s) (hl : x%3 ≠ 0)
    (h : Frugal.compare t u w W V x = true) (j : ℕ) (hj : j<N) :
    raw c (expand s W) (x+s*j) * w ≤ raw d (expand t V) (x+s*j) * u := by
  have hm := size_eq p.suit p.range (p.within x hi hl)
  have ha (i : ℕ) (hi' : i<N) : w * digit (W x) i < high := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right w (hm.2 i hi').2).trans_lt hw
  have hb (i : ℕ) (_ : i<N) : u * raw d (expand t V) (x+t*(3*i)) < high := by
    have hk : (x+t*(3*i))%3 ≠ 0 := by
      rw [Nat.add_mod,Nat.mul_mod t,q.triple]
      simpa using hl
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (raw_bound q.suit q.all hk).2).trans_lt hu
  simp only [Frugal.compare,Bool.or_eq_true,beq_iff_eq,hl,false_or] at h
  rw [q.raw_vec hl (by decide) (by decide),← vec_digit hm.1,vec_mul,vec_mul] at h
  have h' := leAll_spec ha hb h j hj
  rw [p.same _ hi _ hj, show s*j=t*(3*j) by rw [ht];ring, mul_comm _ w, mul_comm _ u]
  exact h'

end Pages

theorem sheet_at (h : sheet t u w W V a b = true) (ha : a ≤ x) (hb : x < a+b) :
    Frugal.compare t u w W V x = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [sheet,Bool.and_eq_true] at h
    by_cases e : x=a+b
    · rw [e];exact h.2
    exact ih h.1 (by omega)

theorem quotients (p : Pages c s W) (q : Pages d t V) (ht : s=3*t)
    (hu : d.vmax*u < high) (hw : c.vmax*w < high)
    (h : ∀ i<s, Frugal.compare t u w W V i = true) :
    Quotients c d (expand s W) (expand t V) u w := by
  intro i hi hl
  have ht₀ := Nat.mod_lt i p.pos
  have hj : i/s < N := by
    rw [p.stride,Nat.mul_comm] at hi
    exact (Nat.div_lt_iff_lt_mul p.pos).mpr hi
  have he := p.compare_unit q ht hu hw ht₀ (p.units hl) (h _ ht₀) _ hj
  rwa [Nat.mod_add_div] at he

#print axioms Pages.total
#print axioms Pages.compare_unit
#print axioms quotients
end CollatzLocal.Frugal.Rise
end

@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Batch PredictJet
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
set_option exponentiation.threshold 500000

def Ledger (W : ℕ → ℕ) : Prop :=
  (∀ i < stride, i % 3 ≠ 0 → size rule (W i) = true) ∧
  (rule.total ≤ cash W 0 stride) ∧ Section rule stride W 0 (3*stride)

theorem pages {W : ℕ → ℕ} (h : ∀ i < stride, i % 3 ≠ 0 → size rule (W i) = true) :
    Pages rule stride W := ⟨suitable,rfl,by decide,by decide,h⟩

theorem table_of {W : ℕ → ℕ} (h : Ledger W) :
    Checked rule (expand stride W) ∧ HasTotal rule (expand stride W) := by
  let p := pages h.1
  exact ⟨p.checked (w:=10) (by decide) h.2.2, p.total h.2.1⟩

#print axioms table_of
end CollatzLocal.Frugal.Rise.Gain
end

/-! Only the lower eight trits are used for indexing the arcs. For
every such arc the invoice is checked on each of its 81 possible lifts. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain.Books
open Batch Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 21000
set_option exponentiation.threshold 600000
variable {B : Bank} {W : ℕ → ℕ} {x y z s t j m : ℕ}

theorem within_at (h : within W j = true) (ht : t < j) :
    size rule (W t) = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [within,Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hi | rfl
    · exact ih h.1 hi
    · exact h.2

theorem sizes (h : Receipt B 0 243 m) (i : ℕ) (hi : i < stride)
    (hu : i%3 ≠ 0) : size rule (grid B i) = true := by
  have hd : i%243%3 = i%3 := Nat.mod_mod_of_dvd _ (by decide)
  unfold stride at hi
  exact within_at (t:=i/243) (W:=B (i%243)) (h.1 (i%243) (Nat.zero_le _) (Nat.mod_lt i (by decide))
    (by rwa [hd])) (by omega)

theorem total_sum (B : Bank) (n : ℕ) :
    total B 0 n = ∑ i ∈ range n, money B i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, zero_add, ih, sum_range_succ]

theorem under (B : Bank) (i n : ℕ) (hi : i < 243) :
    (∑ k ∈ range n, credit (grid B) (i+243*k)) =
      if i%3 = 0 then 0 else chips (B i) n := by
  induction n with
  | zero => simp [chips]
  | succ n ih =>
    rw [sum_range_succ,ih,credit,grid,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _
      (by decide),show (i+243*n)%3 = i%3 by omega,Nat.mod_eq_of_lt hi,
      Nat.div_eq_of_lt hi,zero_add,chips]
    by_cases hu : i%3=0 <;> simp [hu]

theorem amount (B : Bank) : cash (grid B) 0 stride = total B 0 243 := by
  rw [cash_sum,show stride = 243 * 81 by decide,← split_sum _ (by decide : 0<243) 81,
    total_sum]
  exact sum_congr rfl fun i hi => under B i 81 (mem_range.mp hi)

theorem adv (s x : ℕ) : Stack.advance s x = (jump stride)^[s] x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => rw [Stack.advance,ih,Function.iterate_succ_apply]

theorem adv_bound (s : ℕ) (hx : x < 3*stride) :
    (jump stride)^[s] x < 3*stride := by
  induction s generalizing x with
  | zero => exact hx
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    exact ih (Nat.mod_lt _ (by decide))

theorem adv_mod (s : ℕ) {a b : ℕ} (h : a%729=b%729) :
    (jump stride)^[s] a % 729 = (jump stride)^[s] b % 729 := by
  induction s generalizing a b with
  | zero => exact h
  | succ s ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    apply ih
    unfold jump
    rw [Nat.mod_mod_of_dvd _ (by decide : 729 ∣ 3*stride),
      Nat.mod_mod_of_dvd _ (by decide : 729 ∣ 3*stride),Nat.add_mod,Nat.add_mod (4*b),
      Nat.mul_mod,Nat.mul_mod 4 b,h]

theorem runs (p : Pages rule stride (grid B)) (h : Run B x s y) (hz : z < 3*stride)
    (h₀ : z%729 = x) :
    Section rule stride (grid B) z s ∧ (jump stride)^[s] z % 729 = y := by
  induction h generalizing z with
  | @step x s y q hx hy =>
    constructor
    · unfold stride at hz
      have hw := q (z/729) (Nat.zero_le _) (by omega)
      rw [← h₀, Nat.mod_add_div] at hw
      exact Stack.paid p hw
    rw [adv] at hy
    exact (adv_mod s (h₀.trans (Nat.mod_eq_of_lt hx).symm)).trans hy
  | @join x s y t a _ _ l r =>
    obtain ⟨hl,ha⟩ := l hz h₀
    obtain ⟨hr,hb⟩ := r (adv_bound s hz) ha
    refine ⟨hl.append rfl hr,?_⟩
    rwa [Nat.add_comm s,Function.iterate_add_apply]

theorem cycles (p : Pages rule stride (grid B)) (h : Run B 0 729 0)
    (n : ℕ) : Section rule stride (grid B) 0 (n*729) ∧
    (jump stride)^[n*729] 0 % 729 = 0 := by
  induction n with
  | zero => exact ⟨fun i hi => False.elim (by omega), rfl⟩
  | succ n ih =>
    obtain ⟨hr,hy⟩ := runs p h (adv_bound _ (by decide : 0<3*stride)) ih.2
    rw [Nat.succ_mul]
    refine ⟨ih.1.append rfl hr,?_⟩
    rwa [Nat.add_comm,Function.iterate_add_apply]

theorem ledger (h : Receipt B 0 243 879825054067648) (u : Run B 0 729 0) :
    Ledger (grid B) := by
  refine ⟨sizes h,?_,?_⟩
  · rw [amount,h.2]
    decide +kernel
  · exact (cycles (pages (sizes h)) u 81).1

#print axioms sizes
#print axioms amount
#print axioms runs
#print axioms ledger
end CollatzLocal.Frugal.Rise.Gain.Books
end

