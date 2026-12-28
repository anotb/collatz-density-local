module

public import D37VisitCore

/-! Integer evaluation of count histograms. Coefficients occupy disjoint binary places by a bound on total weight. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Digits

variable {α : Type*} {B k l h N S : ℕ} {A : Finset α} {d f : α → ℕ}

def code (B : ℕ) (A : Finset α) (d : α → ℕ) : ℕ :=
  ∑ x ∈ A, B^(d x)

def band (B l h P : ℕ) : ℕ := P % B^(h+1) - P % B^l

def read (B k P : ℕ) : ℕ := band B k k P / B^k

def reverse (B N : ℕ) (p : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range (N+1), p j * B^(N-j)

theorem low (hB : 1 ≤ B) (hf : (∑ x ∈ A, f x) < B) (d : α → ℕ) (k : ℕ) :
    (∑ x ∈ A, f x * B^(d x)) % B^k =
      ∑ x ∈ A with d x < k, f x * B^(d x) := by
  classical
  have ht : (∑ x ∈ A with d x < k, f x * B^(d x)) < B^k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ']
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hf (by positivity : 0 < B^k))
      rw [sum_mul]
      exact (sum_le_sum (s:=A.filter fun x => d x < k+1)
        (f:=fun x => f x * B^(d x)) (g:=fun x => f x * B^k) fun x hx =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (Nat.lt_succ_iff.mp
            (mem_filter.mp hx).2))).trans
        (sum_le_sum_of_subset (filter_subset _ _))
  have hq : B^k ∣ ∑ x ∈ A with ¬ d x < k, f x * B^(d x) :=
    dvd_sum fun x hx => dvd_mul_of_dvd_right
      (pow_dvd_pow B (le_of_not_gt (mem_filter.mp hx).2)) _
  rw [← sum_filter_add_sum_filter_not A (fun x => d x < k),
    Nat.add_mod,Nat.mod_eq_of_lt ht,Nat.mod_eq_zero_of_dvd hq,add_zero,Nat.mod_eq_of_lt ht]


theorem band_weighted (hB : 1 ≤ B) (hf : (∑ x ∈ A, f x) < B)
    (d : α → ℕ) (hl : l ≤ h+1) :
    band B l h (∑ x ∈ A, f x * B^(d x)) =
      ∑ x ∈ A with l ≤ d x ∧ d x ≤ h, f x * B^(d x) := by
  rw [band,low hB hf,low hB hf]
  have he : ∑ x ∈ A with d x < h+1, f x * B^(d x) =
      (∑ x ∈ A with l ≤ d x ∧ d x ≤ h, f x * B^(d x)) +
      ∑ x ∈ A with d x < l, f x * B^(d x) := by
    rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hi : d x < l
    · rw [ite_eq_left (lt_of_lt_of_le hi hl),ite_eq_right
        (show ¬(l ≤ d x ∧ d x ≤ h) from fun p => (not_le.mpr hi) p.1),ite_eq_left hi,zero_add]
    · rw [ite_eq_right hi,add_zero]
      by_cases hh : d x < h+1
      · rw [ite_eq_left hh,ite_eq_left (show l ≤ d x ∧ d x ≤ h from
          ⟨le_of_not_gt hi,Nat.lt_succ_iff.mp hh⟩)]
      · rw [ite_eq_right hh,ite_eq_right
          (show ¬(l ≤ d x ∧ d x ≤ h) from fun p => hh (Nat.lt_succ_iff.mpr p.2))]
  rw [he,Nat.add_sub_cancel]

theorem band_code (hB : 1 ≤ B) (hf : A.card < B) (d : α → ℕ) (hl : l ≤ h+1) :
    band B l h (code B A d) = code B (A.filter fun x => l ≤ d x ∧ d x ≤ h) d := by
  simpa only [code,one_mul] using
    (band_weighted (A:=A) (f:=fun _ => 1) hB (by simpa using hf) d hl)

theorem read_weighted (hB : 1 ≤ B) (hf : (∑ x ∈ A, f x) < B)
    (d : α → ℕ) (k : ℕ) :
    read B k (∑ x ∈ A, f x * B^(d x)) = ∑ x ∈ A with d x = k, f x := by
  have he : (∑ x ∈ A with k ≤ d x ∧ d x ≤ k, f x * B^(d x)) =
      (∑ x ∈ A with d x = k, f x)*B^k := by
    rw [sum_mul]
    have hf' : A.filter (fun x => k ≤ d x ∧ d x ≤ k) = A.filter (fun x => d x = k) := by
      ext x
      simp only [mem_filter]
      exact and_congr_right fun _ => ⟨fun h => Nat.le_antisymm h.2 h.1,
        fun e => ⟨e.ge,e.le⟩⟩
    rw [hf']
    exact sum_congr rfl fun _ hx => by rw [(mem_filter.mp hx).2]
  rw [read,band_weighted hB hf _ (Nat.le_succ k),he,Nat.mul_div_cancel _ (by positivity)]


theorem dot (hB : 1 ≤ B) (h : A.card * (N+1) * S < B)
    (hd : ∀ x ∈ A, d x ≤ N) (p : ℕ → ℕ)
    (hp : ∀ j ≤ N, p j ≤ S) :
    read B N (code B A d * reverse B N p) = ∑ x ∈ A, p (d x) := by
  let U := A ×ˢ range (N+1)
  let e : α × ℕ → ℕ := fun z => d z.1 + (N-z.2)
  let f : α × ℕ → ℕ := fun z => p z.2
  have hb : (∑ z ∈ U, f z) < B := by
    have hu := sum_le_sum (s:=U) (f:=f) (g:=fun _ => S)
      fun z hz => hp _ (Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hz).2))
    rw [sum_const,smul_eq_mul] at hu
    dsimp only [U] at hu
    rw [card_product,card_range] at hu
    exact hu.trans_lt h
  have hv : code B A d * reverse B N p = ∑ z ∈ U, f z * B^(e z) := by
    rw [code,reverse,sum_mul]
    dsimp only [U,f,e]
    rw [sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [pow_add,mul_left_comm]
  rw [hv,read_weighted hB hb,sum_filter]
  dsimp only [U,f,e]
  rw [sum_product]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single_of_mem (d x) (mem_range.mpr (Nat.lt_succ_iff.mpr (hd _ hx)))]
  · rw [ite_eq_left (Nat.add_sub_of_le (hd _ hx))]
  · intro j hj hje
    have hh := mem_range.mp hj
    exact ite_eq_right (show ¬ d x + (N-j) = N by omega)

theorem bits (B h : ℕ) : ∑ v ∈ allWords h, B^(ones v) = (B+1)^h := by
  induction h with
  | zero => simp [allWords]
  | succ h ih =>
    have hinj : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
      intro p q hp
      simp only [List.cons.injEq] at hp
      exact Prod.ext hp.1 hp.2
    rw [allWords,sum_image (fun _ _ _ _ hp => hinj hp),sum_product,Fintype.sum_bool]
    have ht (v : BWord) : ones (true :: v) = ones v + 1 := by simp [ones]
    have hf (v : BWord) : ones (false :: v) = ones v := by simp [ones]
    simp only [ht,hf,pow_succ,←sum_mul,ih]
    ring

theorem move (B : ℕ) (A : Finset α) (d : α → ℕ) (h : ℕ) :
    code B (A ×ˢ allWords h) (fun z => d z.1 + ones z.2) = code B A d * (B+1)^h := by
  simp only [code,sum_product,pow_add,←mul_sum,bits,←sum_mul]

def geo (B n : ℕ) : ℕ := (B^n - 1)/(B-1)

theorem geo_eq (hB : 1 < B) (n : ℕ) : geo B n = ∑ j ∈ range n, B^j := by
  have he (m : ℕ) : (∑ j ∈ range m, B^j) * (B-1) + 1 = B^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,add_mul,add_right_comm,ih,pow_succ,Nat.mul_sub,mul_one]
      have hh := Nat.mul_le_mul_left (B^m) hB.le
      rw [mul_one] at hh
      omega
  rw [geo,←he n,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

theorem geo_code (hB : 1 < B) (l u : ℕ) :
    geo B (u+1-l) = code B (Icc l u) (fun j => j-l) := by
  rw [geo_eq hB,code,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  simp

theorem geo_reverse (hB : 1 < B) (N S : ℕ) :
    S * geo B (N+1) = reverse B N (fun _ => S) := by
  rw [geo_eq hB,← sum_range_reflect (fun j => B^j) (N+1),mul_sum,reverse]
  simp only [Nat.add_sub_cancel]

theorem mass_weighted (hB : 1 < B) (hf : (∑ x ∈ A, f x) < B-1) (d : α → ℕ) :
    (∑ x ∈ A, f x * B^(d x)) % (B-1) = ∑ x ∈ A, f x := by
  classical
  have he : B ≡ 1 [MOD B-1] := by
    have hb := Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (B-1)))
    rwa [show 1+(B-1) = B by omega,add_zero] at hb
  have h (V : Finset α) : (∑ x ∈ V, f x * B^(d x)) ≡ (∑ x ∈ V, f x) [MOD B-1] := by
    induction V using Finset.induction_on with
    | empty => simp only [sum_empty]; exact Nat.ModEq.refl _
    | @insert u U hu ih =>
      rw [sum_insert hu,sum_insert hu]
      have hv := Nat.ModEq.mul_left (f u) (he.pow (d u))
      rw [one_pow,mul_one] at hv
      exact hv.add ih
  exact Eq.trans (show (∑ x ∈ A, f x * B^(d x)) % (B-1) =
    (∑ x ∈ A, f x) % (B-1) from h A) (Nat.mod_eq_of_lt hf)

theorem mass_code (hB : 1 < B) (hA : A.card < B-1) (d : α → ℕ) :
    code B A d % (B-1) = A.card := by
  simpa [code] using mass_weighted (A:=A) (f:=fun _ => 1) hB (by simpa using hA) d

theorem mass_band (hB : 1 < B) (hf : (∑ x ∈ A, f x) < B-1) (d : α → ℕ)
    (hl : l ≤ h+1) :
    band B l h (∑ x ∈ A, f x * B^(d x)) % (B-1) =
      ∑ x ∈ A with l ≤ d x ∧ d x ≤ h, f x := by
  rw [band_weighted hB.le (hf.trans_le (Nat.sub_le _ _)) d hl]
  exact mass_weighted hB ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hf) d

end Digits

#print axioms Digits.dot
#print axioms Digits.band_code
#print axioms Digits.move
#print axioms Digits.mass_code
#print axioms Digits.mass_band

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end
