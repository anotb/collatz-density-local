module

public import Level.Count.Arc.ArcTransfer
public import Level.Five.PrefixMark

/-!
# Covering neighboring skips with a single stronger row test

Take r initial bits off a centered numerator at skip v+r. At count j
with `3^j ≤ 2^r` it is still centered after reduction, now at skip v.
Apply a discounted test there. At every other count use the plain
induction bound. The total price is a short binomial sum.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five.Marked
noncomputable section

variable {s : ℕ} {z : ℂ} {C : ℕ → ℝ} {B δ : ℝ}

def DiscountTest (C : ℕ → ℝ) (B δ : ℝ) (x : ResidueGroup s) : Prop :=
  ∃ (n : ℕ) (a : ℕ → ℕ → ℂ), a 0 0 = 1 ∧ arcCost x a n (arcPrice C B s) ≤ δ * C s

def gridPrice (C : ℕ → ℝ) (s r : ℕ) (δ : ℝ) : ℝ :=
  ∑ j ∈ range (r+1), (r.choose j : ℝ) / 2^r *
    ((if (3 : ℕ)^j ≤ 2^r then δ else 1) * C (s-j))

def gridFreq (x : ResidueGroup s) (r j : ℕ) : ResidueGroup (s-j) :=
  residueReduction (Nat.sub_le s j) (x * 2⁻¹ ^ r)

def GridTest (C : ℕ → ℝ) (B : ℝ) (x : ResidueGroup s) : Prop :=
  ∃ (r : ℕ) (δ : ℝ), r < s ∧ gridPrice C s r δ < C s ∧
    ∀ j ≤ r, (3 : ℕ)^j ≤ 2^r → DiscountTest C B δ (gridFreq x r j)

theorem grid_estimate (hz : ‖z‖ = 1) (hb : ‖after z‖ ≤ B)
    {x : ResidueGroup s} (hx : IsUnit x) (hg : GridTest C B x)
    {M : ℝ} (hm : 1 ≤ M)
    (hc : ∀ d ≤ s, ∀ y : ResidueGroup d, IsUnit y → ‖clock z d y‖ ≤ C d * M) :
    ‖clock z s x‖ < C s * M := by
  obtain ⟨r, δ, hr, hprice, htest⟩ := hg
  have hpos := zero_lt_one.trans_le hm
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hprice hpos)
  refine (norm_dft_le s r x (mark_bounded hz)).trans ?_
  rw [gridPrice, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hjr := mem_range_succ_iff.mp hj
  have hjs := hjr.trans_lt hr
  rw [mul_assoc, price, ite_eq_left hjs, continuation_eq hjs.le, clock_shift, norm_mul,
    norm_pow, hz, one_pow, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hy : IsUnit (gridFreq x r j) := (unit_shift hx r).map _
  split
  next h =>
    obtain ⟨n, a, ha, ht⟩ := htest j hjr h
    have hl := clock_estimate hz hy C hb a ha n hm
      (fun d hd => hc d (hd.trans (Nat.sub_le s j)))
    exact hl.trans (mul_le_mul_of_nonneg_right ht hpos.le)
  next =>
    rw [one_mul]
    exact hc _ (Nat.sub_le s j) _ hy

/-- Each discounted test may control a different number of adjacent skips. -/
theorem grid_certified (hz : ‖z‖ = 1) {K : ℕ}
    (hp : ∀ d ≤ K, 0 < C d) (h0 : 1 ≤ C 0) (hb : ‖after z‖ ≤ B)
    (tests : ∀ d : ℕ, 0 < d → d ≤ K → ∀ x : ResidueGroup d, IsUnit x → GridTest C B x)
    (hs : s ≤ K) (x : ResidueGroup s) (hx : IsUnit x) :
    ‖clock z s x‖ ≤ C s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · exact (clock_unit hz _ _).trans h0
    let f (u : (ResidueGroup s)ˣ) := ‖clock z s (u : ResidueGroup s)‖
    obtain ⟨w, -, hw⟩ := exists_max_image univ f univ_nonempty
    have bound (y : ResidueGroup s) (hy : IsUnit y) : ‖clock z s y‖ ≤ f w := by
      obtain ⟨v, rfl⟩ := hy
      exact hw v (mem_univ _)
    apply (bound x hx).trans
    by_contra! bad
    have hcs := hp s hs
    have hm : 1 ≤ f w / C s := (one_le_div hcs).2 bad.le
    have he : C s * (f w / C s) = f w := by field_simp
    have hc : ∀ d ≤ s, ∀ y : ResidueGroup d, IsUnit y →
        ‖clock z d y‖ ≤ C d * (f w / C s) := by
      intro d hd y hy
      rcases hd.eq_or_lt with rfl | hlt
      · exact (bound y hy).trans_eq he.symm
      exact (ih d hlt (hd.trans hs) y hy).trans
        (le_mul_of_one_le_right (hp d (hd.trans hs)).le hm)
    have hn : f w < C s * (f w / C s) :=
      grid_estimate hz hb w.isUnit (tests s hpos hs _ w.isUnit) hm hc
    exact (lt_irrefl (f w)) (hn.trans_eq he)

theorem grid_center {a : ℤ} {u r j : ℕ} (hj : j ≤ s)
    (h : 2 ^ (u+r+1) * a ≤ (3 : ℤ)^s) (hgood : (3 : ℕ)^j ≤ 2^r) :
    2 ^ (u+1) * a ≤ (3 : ℤ) ^ (s-j) := by
  by_cases hneg : a < 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le).trans (by positivity)
  have h' : (3 : ℤ)^j ≤ 2^r := by exact_mod_cast hgood
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℤ) < 3^j)
  rw [← pow_add, Nat.sub_add_cancel hj]
  have ha := not_lt.mp hneg
  refine (mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℤ) ≤ 2^(u+1) * a)).trans ?_
  rw [mul_right_comm, ← pow_add, show u+1+r = u+r+1 by omega]
  exact h

theorem grid_freq (a : ℤ) (u r j s : ℕ) :
    gridFreq (2 ^ (u+r) * (a : ResidueGroup s)) r j =
      2 ^ u * (a : ResidueGroup (s-j)) := by
  rw [gridFreq, pow_add, mul_right_comm _ (2 ^ r), mul_assoc,
    two_pow_mul_inv_two_pow, mul_one, map_mul, map_intCast, map_pow, map_ofNat]

end
end CollatzLocal.Narrow
end
