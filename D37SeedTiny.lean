module

public import D37SeedProof
public import D37SeedTree
public import Level.Five.ClassWordNum
public import Level.Five.ClassWordCode

/-! A rank 29 prefix search with a real and a trit cut at every node. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Tiny
open Finset FourRoute CollatzPosDens.Level.FixedTime
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

theorem class_real (v : BWord) :
    (classNum v : ℝ) = (boff v:ℝ)*2^v.length := by
  have e := congrArg (fun q : ℚ => (q:ℝ)) (classNum_eq v)
  push_cast at e
  exact e

theorem max_gain {v : BWord} {r : ℕ} (hr : ones v ≤ r) :
    classNum v * 2^r + 2^v.length*2^r ≤ 2^v.length*3^r := by
  have he := (offset_bound v).trans (sub_le_sub_right
    (pow_le_pow_right₀ (show (1:ℝ) ≤ 3/2 by norm_num) hr) 1)
  rw [div_pow, le_sub_iff_add_le,le_div_iff₀ (by positivity)] at he
  have h : (classNum v:ℝ)*2^r+2^v.length*2^r ≤ 2^v.length*3^r := by
    rw [class_real]
    linarith only [mul_le_mul_of_nonneg_left he
      (show (0:ℝ) ≤ 2^v.length by positivity)]
  exact_mod_cast h

theorem viable_of {v : BWord} {a j c : ℕ}
    (hc : c = a+3^j*classNum v) (hj : j+ones v ≤ 29)
    (he : c ≡ T [MOD 3^(j+ones v)]) (hlo : X < c+R) (hhi : c ≤ X+R) :
    viable v.length j a = true := by
  have hm := he.of_dvd (pow_dvd_pow 3 (Nat.le_add_right j (ones v)))
  change c % 3^j = T % 3^j at hm
  rw [hc,Nat.add_mul_mod_self_left] at hm
  rw [viable,decide_eq_true_eq]
  refine ⟨(Nat.le_add_right _ _).trans (hc ▸ hhi),hm,?_⟩
  have hg := max_gain (show ones v ≤ 29-j by omega)
  rw [hc] at hlo
  linarith only [Nat.mul_lt_mul_of_pos_right hlo (show 0 < 2^(29-j) by positivity),
    Nat.mul_le_mul_left (3^j) hg]

theorem scan_sound {v : BWord} {a j c : ℕ}
    (hc : c = a+3^j*classNum v) (hj : j+ones v ≤ 29)
    (he : c ≡ T [MOD 3^(j+ones v)]) (hlo : X < c+R) (hhi : c ≤ X+R)
    (hs : scan v.length j a = true) :
    j+ones v = 29 ∧ (c = first ∨ c = last) := by
  induction v generalizing a j with
  | nil =>
    have hval := viable_of hc hj he hlo hhi
    rw [List.length_nil] at hval hs
    rw [scan,ite_eq_left hval,finish,decide_eq_true_eq] at hs
    simpa only [ones,List.count_nil,Nat.add_zero,hc,classNum,mul_zero] using hs
  | cons b v ih =>
    have hval := viable_of hc hj he hlo hhi
    rw [List.length_cons] at hval hs
    rw [scan,ite_eq_left hval] at hs
    by_cases h : j=29
    · rw [ite_eq_left h,finish,decide_eq_true_eq] at hs
      have ho : ones (b::v) = 0 := by omega
      have hz := max_gain ho.le
      rw [pow_zero,pow_zero,mul_one,mul_one] at hz
      have hc0 : classNum (b::v) = 0 := by omega
      rw [hc0,mul_zero,Nat.add_zero] at hc
      rw [hc,ho,Nat.add_zero]
      exact hs
    rw [ite_eq_right h,Bool.and_eq_true] at hs
    cases b
    · have ht : ones (false::v) = ones v := by simp [ones]
      rw [ht] at he hj ⊢
      rw [classNum] at hc
      exact ih hc hj he hs.1
    have ht : j+ones (true::v) = j+1+ones v := by simp only [ones,List.count_cons_self]; omega
    rw [ht] at he hj ⊢
    rw [classNum] at hc
    have hl : c = a+3^j*2^v.length+3^(j+1)*classNum v := by
      rw [hc,pow_succ]
      ring
    exact ih hl hj he hs.2

theorem tiny {u : BWord} {j : ℕ} (hu : u.length = 131) (ho : ones u = j) (hj : j ≤ 29)
    (hc : classNum u ≡ T [MOD 3^j]) (hl : X < classNum u+8192*3^j)
    (hh : classNum u ≤ X+R) : j=29 ∧ (classNum u = first ∨ classNum u = last) := by
  have hp : 8192*3^j ≤ R :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3) hj)).trans (by decide +kernel)
  have h := scan_sound (a:=0) (j:=0) (v:=u)
    (by simp : classNum u = 0+3^0*classNum u)
    (by simpa only [Nat.zero_add,ho] using hj)
    (by simpa only [Nat.zero_add,ho] using hc)
    (hl.trans_le (Nat.add_le_add_left hp _)) hh (by rw [hu]; exact tree)
  simpa only [Nat.zero_add,ho] using h

open _root_.CollatzLocal.Five CollatzPosDens

theorem residue {u : BWord} {j : ℕ} {y : ResidueGroup 37}
    (hu : u.length = 131) (hy : headResidue 37 u = ↑address-3^j*y) :
    classNum u ≡ T [MOD 3^min j 37] ∧
    (classNum u:ResidueGroup 37) = 2^131*(↑address - 3^j*y) := by
  have h : boff u * 2^u.length = ((classNum u:ℤ):ℚ) := by
    rw [Int.cast_natCast,classNum_eq]
  have e : (classNum u:ResidueGroup 37) = 2^131*(↑address - 3^j*y) := by
    rw [← hy,headResidue,dyadicRed_boff 37 u h,Int.cast_natCast,hu,
      mul_left_comm,two_pow_mul_inv_two_pow,mul_one]
  refine ⟨?_,e⟩
  have hr : (↑(classNum u + 3^j*(2^131*y.val):ℕ):ResidueGroup 37) = ↑T := by
    rw [show T = address*2^131 from rfl,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_ofNat,ZMod.natCast_zmod_val,e]
    ring
  have hc : classNum u + 3^j*(2^131*y.val) ≡ T [MOD 3^37] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hr
  have hL : 3^min j 37 ∣ 3^j * (2^131*y.val) :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_left _ _)) _
  have ha := hc.of_dvd (pow_dvd_pow 3 (min_le_right j 37))
  have h0 := Nat.ModEq.add_left (classNum u) hL.zero_modEq_nat
  rw [Nat.add_zero] at h0
  exact h0.trans ha

theorem integer_bounds {u : BWord} {j : ℕ} (hu : u.length = 131)
    (h1 : center - 8192*3^j/2^131 < (boff u:ℝ)) (h2 : (boff u:ℝ) ≤ center+1/2^67) :
    X < classNum u + 8192*3^j ∧ classNum u ≤ X+R := by
  have e := class_real u
  rw [hu] at e
  have ex : (X:ℝ) = center * 2^131 := by norm_num [X,center]
  have h : (X:ℝ) < (classNum u:ℝ) + 8192*3^j := by
    rw [ex,e]
    linarith only [h1]
  have h' : (classNum u:ℝ) ≤ (X:ℝ)+R := by
    rw [e,ex,R,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [h2]
  exact ⟨by exact_mod_cast h,by exact_mod_cast h'⟩

theorem singleton {u v : BWord} {j : ℕ} (hu : u.length = 131) (hv : v.length = 131)
    (ho : ones u = j) (hp : ones v = j)
    (hu' : classNum u = first ∨ classNum u = last)
    (hv' : classNum v = first ∨ classNum v = last)
    (hr : (classNum u:ResidueGroup 37) = ↑(classNum v)) : u = v := by
  have h : first % 3^37 ≠ last % 3^37 := by decide +kernel
  have hm : classNum u % 3^37 = classNum v % 3^37 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hr
  apply classNum_inj (hu.trans hv.symm) (ho.trans hp.symm)
  rcases hu' with hu'|hu' <;> rcases hv' with hv'|hv' <;> rw [hu',hv'] at hm ⊢
  · exact (h hm).elim
  exact (h hm.symm).elim

#print axioms tree
#print axioms tiny
#print axioms residue
#print axioms integer_bounds
#print axioms singleton

end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Tiny
end
