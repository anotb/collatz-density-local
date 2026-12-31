module

public import Level.Five.GateNarrowTreeGather
public import PaceCheck

/-!
# Reading three ternary rows in parallel

At a fixed credit, group indices by their low trits. Each of the eight
affine lookups gives equally spaced fields of one packed row.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew.Fast

open CollatzLocal.Batch Pack

variable {n r k c i h j : ℕ} {p : ℕ → ℕ → ℕ}

theorem row_test (hn : 6 ≤ n) (hk : n ≤ 2^k) (hh : h < r)
    (ha : test n r k p c h = true) (hj : j < n) :
    row (fun d => value n r (p d)) c (h + r*j) := by
  have hv (d a b z : ℕ) := value_le (show 0 < n by omega) r (p d) (a*(h+r*z)+b)
  have hd (a b : ℕ) (h₁ : 2 ≤ a) (h₂ : a ≤ 12) (h₃ : b ≤ 10) :=
    read_pick hn hk hh h₁ h₂ h₃
  simp only [test,Bool.and_eq_true,and_assoc,
    hd 3 0 (by decide) (by decide) (by decide),
    hd 3 1 (by decide) (by decide) (by decide),
    hd 3 2 (by decide) (by decide) (by decide),
    hd 12 1 (by decide) (by decide) (by decide),
    hd 12 5 (by decide) (by decide) (by decide),
    hd 12 9 (by decide) (by decide) (by decide),
    hd 4 1 (by decide) (by decide) (by decide),
    hd 2 1 (by decide) (by decide) (by decide), vec_mul, vec_sum] at ha
  obtain ⟨h0,h1,h2⟩ := ha
  have left (b i : ℕ) (_ : i<n) :
      268435456 * value n r (p c) (3*(h+r*i)+b) < high :=
    (Nat.mul_le_mul_left _ (hv c 3 b i)).trans_lt (by decide)
  have eq (q : Prop) [Decidable q] (b y : ℕ) : (if q then 0 else b) * y = if q then 0 else b*y := by
    split <;> simp
  unfold row
  simp only [← eq]
  refine ⟨compare_ok (left 0) ?_ h0 j hj,compare_ok (left 1) ?_ h1 j hj,
    compare_ok (left 2) ?_ h2 j hj⟩
  · exact fun i _ => (Nat.mul_le_mul_left _ (hv _ _ _ i)).trans_lt (by decide)
  · intro i _
    have a := hv (min 26 (c+4)) 12 5 i
    have b := hv (c-1) 4 1 i
    unfold high
    split <;> omega
  · intro i _
    have a := hv (min 26 (c+4)) 12 9 i
    have b := hv (c-3) 2 1 i
    unfold high
    split <;> omega

theorem from_grid (hn : 6 ≤ n) (hk : n ≤ 2^k) (hr : 6 ≤ r)
    (ht : 134217727 ≤ 64 * digit (clean n (p 1 5)) 0)
    (cov : ∀ c ≤ 26, Cover (test n r k p c) 0 r) : Certificate := by
  have hp : 0 < r := by omega
  have ht' : 134217727 ≤ 64 * value n r (p 1) 5 := by
    rw [value,Nat.mod_eq_of_lt (by omega : 5<r),Nat.div_eq_of_lt (by omega : 5<r),
      Nat.zero_mod]
    exact ht
  refine ⟨fun c => value n r (p c),by omega,fun c i _ =>
    (value_le (by omega) r (p c) i).trans ht',?_⟩
  intro c z hc
  have hh := Nat.mod_lt (z % (r*n)) hp
  have hj : (z % (r*n)) / r < n := (Nat.div_lt_iff_lt_mul hp).mpr
    (by rw [mul_comm n r]; exact Nat.mod_lt _ (by positivity))
  have hw := row_test hn hk hh ((cov c hc).span.all _ hh) hj
  rw [Nat.mod_add_div] at hw
  have pull (d a b : ℕ) :
      value n r (p d) (a * (z % (r*n)) + b) = value n r (p d) (a*z+b) := by
    rw [← value_mod n r (p d) (a*(z%(r*n))+b),← value_mod n r (p d) (a*z+b)]
    exact congrArg (value n r (p d)) (((Nat.mod_modEq z (r*n)).mul_left a).add_right b)
  have three : value n r (p c) (3 * (z % (r*n))) = value n r (p c) (3*z) := pull c 3 0
  simpa only [row,three,pull] using hw

theorem verified : Certificate :=
  from_grid (n:=81) (k:=7) (r:=27) (p:=packet)
    (by decide) (by decide) (by decide) (by decide +kernel) coverage

#print axioms verified
#print axioms row_test
#print axioms from_grid

end CollatzLocal.Narrow.Renew.Fast
end
