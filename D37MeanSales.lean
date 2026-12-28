module
public import D37MeanPay
public import D37MeanAnchor

/-! Direct short sums and differences of long cumulative sums give the same
contribution from each strip. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 6000

variable {t b i j c : ℕ} {P : ℕ → ℕ → ℕ}

theorem view (ht : t≤138) (b i : ℕ) : readAt (actual t) b i = atCount b t 37 i := by
  have hf : first t=37 := ite_eq_left (by omega : t≤148)
  rw [readAt,atCount,hf,ite_eq_right (lt_irrefl _),Nat.sub_self,Nat.mul_zero,Nat.zero_add,
    Nat.shiftRight_eq_div_pow,pow_mul,Batch.digit,Batch.base_two]

theorem prefix_step (ht : t≤138) (b c : ℕ) :
    primitive anchor b t (c+1) =
      primitive anchor b t c + rawUnit c * readAt (actual t) b c := by
  rw [view ht,primitive,primitive,sum_range_succ]
  rfl

theorem direct_eq (ht : t≤138) (b a n : ℕ) :
    primitive anchor b t (a+n) =
      primitive anchor b t a + direct (actual t) b a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,prefix_step ht, ih,Nat.add_assoc,direct]

theorem book_eq (ht : t≤138) (hz : ∀ u<2, P u 0=0)
    (hp : ∀ k<M, Advance (actual t) P (0+k)) (hb : b<2) (hi : i≤M) :
    P b i = primitive anchor b t i := by
  induction i with
  | zero => rw [hz _ hb,primitive,sum_range_zero]
  | succ i ih =>
    have h := hp i hi b hb
    rw [Nat.zero_add] at h
    rw [h,ih (by omega),prefix_step ht]

theorem span_eq (ht : t≤138) (ha : Opening (actual t) P t) (hb : b<2)
    (hij : i≤j) (hj : j≤M) :
    Z*primitive anchor b t j =
      Z*primitive anchor b t i + Z*span (actual t) P t b i j := by
  have hh := direct_eq ht b i (j-i)
  rw [Nat.add_sub_of_le hij] at hh
  rw [← Nat.mul_add,span]
  split
  · rw [hh]
  next hl =>
    obtain ⟨hz,hp⟩ := ha.resolve_left hl
    rw [book_eq ht hz hp hb hj,book_eq ht hz hp hb (hij.trans hj),hh,Nat.add_sub_cancel_left]

theorem key_eq (ht : t≤138) (ha : Opening (actual t) P t) (hb : b<2)
    (hk : Ticket anchor positions t i) (h : Stationary profile) :
    one (actual t) P t b i =
      endpointCredit anchor b t (rightKey (positions t i)) -
      endpointCredit anchor b t (leftKey (positions t i)) := by
  obtain ⟨_,⟨hj,_,_,hc,_⟩,hij⟩ := hk
  have hh := (h.checked _ hj).2.2.1
  rw [← hc] at hh
  unfold one endpointCredit localCredit
  simp only [view ht]
  rw [span_eq ht ha hb hij hh.le]
  omega

theorem list_sum (F : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (t b n : ℕ) :
    receiptsAt F P t b 0 n = ∑ i ∈ range n, one F P t b i := by
  induction n with
  | zero => rw [receiptsAt,sum_range_zero]
  | succ n ih => rw [receiptsAt,ih,Nat.zero_add,sum_range_succ]

theorem sale_bound (h : Stationary profile) (ht : t≤138) (hb : b<2)
    (hk : ∀ i < (Intake.tape t).n, Ticket anchor positions t i) (hs : Sale (actual t) t) :
    due b t ≤ ∑ i ∈ range (Intake.tape t).n,
      (endpointCredit anchor b t (rightKey (positions t i)) -
       endpointCredit anchor b t (leftKey (positions t i))) := by
  obtain ⟨P,ha,hp⟩ := hs
  have he := hp b hb
  rw [Receivable,list_sum] at he
  exact he.trans_eq (sum_congr rfl fun i hi => key_eq ht ha hb (hk i (mem_range.mp hi)) h)

#print axioms span_eq
#print axioms key_eq
#print axioms sale_bound
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
