module
public import D37CarryMove
public import D37CarryBits
public import D37CarryProduct
public import D37CarryIndex
public import D37HeaderLite

/-! Every accepted row supplies both of the required eleven-mark lists
at each prescribed offset. -/
@[expose] public section
namespace CollatzLocal.CarryCheck
open Batch CollatzPosDens.Level.FixedTime Fold
open Narrow.DensityRoute.Port.Header.Five (Marks)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

theorem to_marks (v : BWord) :
    Marks v.length (CollatzPosDens.Level.FixedTime.ones v) (numerator v) := by
  induction v with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons b v ih =>
    obtain ⟨l,hl,hn,hv⟩ := ih
    cases b
    · refine ⟨l,?_,by simpa [CollatzPosDens.Level.FixedTime.ones] using hn,hv⟩
      cases l with
      | nil => rfl
      | cons z zs =>
        simp only [Header.valid,Bool.and_eq_true,decide_eq_true_eq] at hl ⊢
        exact ⟨Nat.lt_succ_of_lt hl.1,hl.2⟩
    refine ⟨v.length::l,?_,by simp [hn,CollatzPosDens.Level.FixedTime.ones],?_⟩
    · simp [Header.valid,hl]
    rw [Header.value,hv,numerator]

theorem Row.sound {w c o l b : ℕ} (h : Row w c o l b) :
    Narrow.DensityRoute.Port.Header.Five.Row w c o b l := by
  cases h with
  | @read n A hn hc hp =>
    intro t ht
    have ord := (ordered_data hc.1 (by decide) hc.2.2.2.1).1
    have series := poly_series 13 hc.1 ord
    obtain ⟨k,hk,hbit⟩ := caught hp ht
    obtain ⟨i,hi,j,hj,eq⟩ := pair_of_bit hn series hk hbit
    have exists_marks (a : ℕ) (ha : a < n) : Marks w 11 (c+3^12*digit A a) := by
      obtain ⟨v,hv,ho,hnum⟩ := words hc a ha
      have hm := to_marks v
      rw [hv,ho,hnum] at hm
      exact hm
    exact ⟨_,_,eq,exists_marks i hi,exists_marks j hj⟩

theorem Catalog.sound {F : ℕ → ℕ} {a b : ℕ} (h : Catalog F a b) :
    ∀ i, a ≤ i → i < b → Entry (F i) := by
  induction h with
  | @one j v he h =>
    intro i hi hu
    rwa [show i=j by omega,he]
  | @add a b c _ _ ih jh =>
    intro i hi hu
    by_cases hl : i < b
    · exact ih i hi hl
    exact jh i (by omega) hu

#print axioms Row.sound
#print axioms Catalog.sound
end CollatzLocal.CarryCheck
end
