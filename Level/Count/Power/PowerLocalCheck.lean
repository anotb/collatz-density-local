module

public import Level.Count.Power.PowerLocalPrice

/-!
# Checking a dyadic angle cell

The only witness for an individual interval is the length of the cut.
The integer transfer starts at one and rounds both coordinates after
each averaging step. Two Newton upper bounds give the price of a disk.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerLocal
open Five.Baby (Point Inside origin coord)
open ArcInteger Five Five.Residual CollatzPosDens

def upper (s r : ℕ) : ℕ := (s + r * r) / (2 * r) + 1

def disk (x y : ℤ) : Point :=
  let s := x.natAbs ^ 2 + y.natAbs ^ 2
  let t := max x.natAbs y.natAbs + min x.natAbs y.natAbs / 2 + 1
  ⟨x,y,upper s (upper s t)⟩

theorem upper_ok (s : ℕ) {r : ℕ} (h : 0 < r) : s ≤ upper s r ^ 2 := by
  have hh : s + r * r < upper s r * (2 * r) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have he : (s : ℤ) + r * (r : ℤ) < (upper s r : ℤ) * (2 * r : ℤ) := by exact_mod_cast hh
  have hs : (s : ℤ) ≤ (upper s r : ℤ) ^ 2 := by
    nlinarith only [he,sq_nonneg ((upper s r : ℤ) - r)]
  exact_mod_cast hs

theorem disk_ok (x y : ℤ) : Valid (disk x y) := by
  let s := x.natAbs ^ 2 + y.natAbs ^ 2
  let t := max x.natAbs y.natAbs + min x.natAbs y.natAbs / 2 + 1
  have hn := upper_ok s (show 0 < upper s t from Nat.succ_pos _)
  have he : ((x.natAbs : ℕ) : ℤ) ^ 2 + ((y.natAbs : ℕ) : ℤ) ^ 2 ≤
      ((upper s (upper s t) : ℕ) : ℤ) ^ 2 := by exact_mod_cast hn
  rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs] at he
  unfold Valid Inside
  simpa only [disk,s,t,sq] using he

def advance (a b z : Point) : Point :=
  disk ((R48 * a.x + (b.x * z.x - b.y * z.y)) / (2 * (R48 : ℤ)))
    ((R48 * a.y + (b.x * z.y + b.y * z.x)) / (2 * (R48 : ℤ)))

private theorem near_div (x y : ℤ) {d : ℤ} (hd : 0 < d) :
    (x - d * (x / d)) ^ 2 + (y - d * (y / d)) ^ 2 ≤ (2 * d) ^ 2 := by
  have he (a : ℤ) : a - d * (a / d) = a % d := by rw [Int.emod_def]
  have hb (a : ℤ) : (a % d) ^ 2 ≤ d ^ 2 :=
    pow_le_pow_left₀ (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos _ hd).le _
  rw [he,he]
  nlinarith only [hb x,hb y,sq_nonneg d]

theorem advance_ok (a b z : Point) : Near R48 a b z (advance a b z) (4 * R48) := by
  unfold Near advance disk Inside
  dsimp only
  rw [Nat.cast_mul 4,Nat.cast_ofNat,show 4 * (R48 : ℤ) = 2 * (2 * (R48 : ℤ)) by ring,
    ← sq,← sq,← sq]
  exact near_div _ _ (by norm_num [R48])

def wobble (d t j : ℕ) : ℕ :=
  32 + min (2 * R48) (44 * 3 ^ j * R48 / (7 * d * 2 ^ (t+1)) + 1)

theorem wobble_ok {d : ℕ} (hd : 0 < d) (t j : ℕ) : Variation 1 d t j (wobble d t j) := by
  let n := 44 * 3 ^ j * R48
  let k := 7 * d * 2 ^ (t+1)
  rcases le_total (2 * R48) (n / k + 1) with h | h
  · left
    rw [wobble,min_eq_left h]
  right
  have hk : 0 < k := by unfold k; positivity
  have he : n < (n / k + 1) * k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  rw [wobble,min_eq_right h,add_mul,mul_one]
  exact Nat.add_le_add_left he.le _

structure Frame where
  u : ℕ
  b : ℕ
  l : ℕ
  d : ℕ

namespace Frame

def rot (F : Frame) (t j : ℕ) : Point :=
  Seed.root ((F.l + F.d * F.b * 2 ^ F.u) * 3 ^ j) (F.d * 2 ^ (t+1))

def row (F : Frame) : Row
  | 0 => fun j => if j = 0 then ⟨M,0,M⟩ else origin
  | t+1 => fun j =>
    advance (if j ≤ t then Orbit.atNat (row F t) j else origin)
      (if j = 0 then origin else Orbit.atNat (row F t) (j-1))
      (F.rot t (j-1))

theorem row_eq (F : Frame) (t j : ℕ) :
    F.row (t+1) j = advance (left F.row t j) (right F.row t j) (F.rot t (j-1)) := by
  rw [row]
  simp only [Orbit.atNat_eq,left,right]

theorem row_ok (F : Frame) (t j : ℕ) : Valid (F.row t j) := by
  cases t with
  | zero =>
    rw [row]
    simp only
    split
    · exact (by decide +kernel : Valid ⟨M,0,M⟩)
    exact valid_origin
  | succ t =>
    rw [row_eq,advance]
    exact disk_ok _ _

def charge (F : Frame) (t j : ℕ) : ℕ :=
  (4 * R48 + (right F.row t j).b * wobble F.d t (j-1)) / (2 * R48) + 1

theorem paid (F : Frame) (t j : ℕ) :
    Paid R48 (left F.row t j) (right F.row t j) (F.rot t (j-1))
      (F.row (t+1) j) (wobble F.d t (j-1)) (F.charge t j) := by
  rw [row_eq]
  refine Or.inr ⟨advance_ok _ _ _,?_⟩
  rw [mul_comm (2 * R48)]
  exact ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2 * R48)).mp (Nat.lt_succ_self _)).le

def test (F : Frame) (h n : ℕ) : Bool :=
  decide (0 < F.d ∧ n ≤ F.u + h ∧ n ≤ 24) &&
  Swap.checkRange (fun i => decide (1000 * debit n F.row F.charge (weights i) ≤
    limit F.u i * (M * K))) 0 14

end Frame

noncomputable section

variable {a : ℤ} {s u h b n t : ℕ}

private theorem phase_small (hb : (2 : ℤ) ^ h ∣ a + b * 3 ^ s) (ht : t < u + h) (j : ℕ) :
    turn (-(2 ^ u * (a : ResidueGroup s))) t j =
      circle (angle ((2 : ℝ) ^ u * a / 3 ^ s) u b t j) := by
  obtain ⟨k, hk⟩ := hb
  let m := (2 : ℤ) ^ (u+h-(t+1)) * k
  have hm : (2 : ℤ) ^ (t+1) * m = 2^u * (a + b*3^s) := by
    rw [hk, show m = (2 : ℤ) ^ (u+h-(t+1)) * k by rfl,
      ← mul_assoc, ← pow_add, Nat.add_sub_of_le ht, pow_add, mul_assoc]
  have he : (m : ResidueGroup s) = 2 ^ u * a * (2⁻¹) ^ (t+1) := by
    have hh := congrArg (fun q : ℤ => (q : ResidueGroup s)) hm
    push_cast at hh
    rw [three_pow_self_residueGroup, mul_zero, add_zero] at hh
    apply ((isUnit_two_residueGroup s).pow (t+1)).mul_left_cancel
    rw [hh, mul_left_comm (2 ^ (t+1)), two_pow_mul_inv_two_pow, mul_one]
  have hc : (2 : ℂ) ^ (t+1) * m = 2^u * (a + b*3^s) := by exact_mod_cast hm
  rw [turn, neg_mul, mul_neg, neg_neg, ← he,
    ← show ((3^j * m : ℤ) : ResidueGroup s) = 3^j * m by push_cast; rfl,
    fxChar_intCast, circle, angle]
  congr 1
  push_cast
  have hm' : (m : ℂ) = 2^u * (a + b*3^s) / (2 : ℂ)^(t+1) := by
    rw [eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), mul_comm]
    exact hc
  rw [hm']
  field_simp
  <;> ring

theorem Frame.sound {F : Frame} (hx : F.test h n = true)
    (hs : 17 ≤ s) (ht : s ≤ 190) (hb : (2 : ℤ) ^ h ∣ a + F.b * 3 ^ s)
    (ha : |(2 : ℝ) ^ F.u * a / 3 ^ s - (F.l : ℝ) / F.d| ≤ 1 / (F.d : ℝ)) :
    DiscountTest C 1 (delta s F.u) (2 ^ F.u * (a : ResidueGroup s)) := by
  rw [Frame.test,Bool.and_eq_true] at hx
  obtain ⟨hd,hbnd,hn⟩ : 0 < F.d ∧ n ≤ F.u + h ∧ n ≤ 24 := of_decide_eq_true hx.1
  have hc : 1000 * debit n F.row F.charge (weights (key s)) ≤
      limit F.u (key s) * (M * K) :=
    of_decide_eq_true (Swap.checkRange_sound hx.2 (Nat.zero_le (key s)) (by unfold key; omega))
  have hu : (debit n F.row F.charge (weights (key s)) : ℝ) ≤ delta s F.u * (M * K : ℝ) := by
    rw [delta,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0 : ℝ) < 1000),mul_comm _ 1000]
    exact_mod_cast hc
  let row := fun i j => value M (F.row i j)
  let z := fun i j => value R48 (F.rot i j)
  let E := fun t j => variation (1 / (F.d : ℝ)) t j + 32 / (R48 : ℝ)
  have h₀ : row 0 0 = 1 := by norm_num [row,Frame.row,value,M,coord]
  have hp (j : ℕ) (_ : j ≤ n) : 0 ≤ arcPrice C 1 s j := by
    rw [arc_eq]
    exact (C_pos _).le
  have hplus : DiscountTest C 1 (delta s F.u) (-(2 ^ F.u * (a : ResidueGroup s))) := by
    refine ⟨n,row,h₀,(cost_le_feeTotal _ _ (E := E) (W := z) hp ?_).trans ?_⟩
    · intro t ht' j _
      rw [phase_small hb (ht'.trans_le hbnd)]
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
        (interval_phase ha F.u F.b t j) ?_)
      exact midpoint hd _ _ _ _ _ (Seed.root_ok _ _)
    refine le_trans (account (q := F.charge) (A := F.row) (F := fee row z E)
      (C_pos s) (by decide : 0 < M) (by decide : 0 < K) hp
      (fun _ hj => weight_bound hs ht (hj.trans hn))
      (fun j _ => F.row_ok n j) ?_) ?_
    · intro t ht' j hj
      refine fee_bound (by decide : 0 < M) (by decide : 0 < R48)
        (fun t _ j _ => F.row_ok t j) ht' hj ?_ (F.paid t j)
      simpa only [Nat.cast_one] using Variation.bound hd (wobble_ok hd t (j-1))
    have hm : 0 < (M : ℝ) := by norm_num [M]
    have hk : 0 < (K : ℝ) := by norm_num [K]
    have hcs := C_pos s
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
    field_simp
  simpa only [neg_neg] using hplus.neg

end
end CollatzLocal.Narrow.PowerLocal
end
