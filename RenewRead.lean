module

public import Level.Five.GateNarrowTreeGather
public import RenewKernel

/-!
# Reading rescaled packets

At a fixed credit, group indices by their low trits. Each of the eight
affine lookups gives equally spaced fields of one packed row.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open CollatzLocal.Batch Pack

variable {n r k c i h j : ℕ} {p s : ℕ → ℕ → ℕ}

def weight (n r : ℕ) (p s : ℕ → ℕ → ℕ) (c z : ℕ) :=
  factor s c (z%r) * value n r (p c) z

theorem weight_le (hn : 0 < n) (r : ℕ) (p s : ℕ → ℕ → ℕ) (c z : ℕ) :
    weight n r p s c z ≤ 122000 * 134217727 :=
  Nat.mul_le_mul (min_le_left ..) (value_le hn ..)

theorem weight_mod (n r : ℕ) (p s : ℕ → ℕ → ℕ) (c z : ℕ) :
    weight n r p s c (z%(r*n)) = weight n r p s c z := by
  rw [weight,weight,value_mod,Nat.mod_mod_of_dvd z (dvd_mul_right r n)]

theorem read_scaled {a b : ℕ} (hn : 6 ≤ n) (hk : n ≤ 2 ^ k) (hh : h < r)
    (ha : 2 ≤ a) (ha' : a ≤ 12) (hb : b ≤ 10) (p s : ℕ → ℕ → ℕ) (c : ℕ) :
    scaledPick n r k p s c h a b =
      vec n (fun j => weight n r p s c (a * (h + r*j) + b)) := by
  rw [scaledPick,read_pick hn hk hh ha ha' hb,vec_mul]
  congr 1
  funext j
  have eq : a*(h+r*j)+b = a*h+b + r*(a*j) := by
    rw [mul_add, mul_left_comm a r, add_right_comm]
  rw [weight,eq,Nat.add_mul_mod_self_left]

theorem row_test (hn : 6 ≤ n) (hk : n ≤ 2^k) (hh : h < r)
    (ha : test n r k p s c h = true) (hj : j < n) :
    row (weight n r p s) c (h + r*j) := by
  have hv (d a b z : ℕ) := weight_le (show 0 < n by omega) r p s d (a*(h+r*z)+b)
  have hd (a b : ℕ) (h₁ : 2 ≤ a) (h₂ : a ≤ 12) (h₃ : b ≤ 10) :=
    read_scaled hn hk hh h₁ h₂ h₃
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
      262144 * weight n r p s c (3*(h+r*i)+b) < high :=
    (Nat.mul_le_mul_left _ (hv c 3 b i)).trans_lt (by decide)
  have eq (b y : ℕ) : (if c = 0 then 0 else b) * y = if c = 0 then 0 else b*y := by
    split <;> simp
  unfold row
  simp only [← eq]
  refine ⟨compare_ok (left 0) ?_ h0 j hj,compare_ok (left 1) ?_ h1 j hj,
    compare_ok (left 2) ?_ h2 j hj⟩
  · exact fun i _ => (Nat.mul_le_mul_left _ (hv _ _ _ i)).trans_lt (by decide)
  · intro i _
    have a := hv (min 13 (c+2)) 12 5 i
    have b := hv c 4 1 i
    unfold high
    split <;> omega
  · intro i _
    have a := hv (min 13 (c+2)) 12 9 i
    have b := hv (c-1) 2 1 i
    unfold high
    split <;> omega

theorem from_grid (hn : 6 ≤ n) (hk : n ≤ 2^k) (hr : 6 ≤ r)
    (ht : 122000 * 134217727 ≤ 64 * weight n r p s 1 5)
    (cov : ∀ c ≤ 13, Cover (test n r k p s c) 0 r) : Certificate := by
  have hp : 0 < r := by omega
  refine ⟨weight n r p s,by omega,fun c i _ =>
    (weight_le (by omega) r p s c i).trans ht,?_⟩
  intro c z hc
  have hh := Nat.mod_lt (z % (r*n)) hp
  have hj : (z % (r*n)) / r < n := (Nat.div_lt_iff_lt_mul hp).mpr
    (by rw [mul_comm n r]; exact Nat.mod_lt _ (by positivity))
  have hw := row_test hn hk hh ((cov c hc).span.all _ hh) hj
  rw [Nat.mod_add_div] at hw
  have pull (d a b : ℕ) :
      weight n r p s d (a * (z % (r*n)) + b) = weight n r p s d (a*z+b) := by
    rw [← weight_mod n r p s d (a*(z%(r*n))+b),← weight_mod n r p s d (a*z+b)]
    exact congrArg (weight n r p s d) (((Nat.mod_modEq z (r*n)).mul_left a).add_right b)
  have three : weight n r p s c (3 * (z % (r*n))) = weight n r p s c (3*z) := pull c 3 0
  simpa only [row,three,pull] using hw

#print axioms read_scaled
#print axioms row_test
#print axioms from_grid

end CollatzLocal.Narrow.Renew
end
