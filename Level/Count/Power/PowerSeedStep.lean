module

public import Level.Count.Power.PowerMixed
public import Level.Count.Arc.ArcInteger
public import Level.Count.Arc.ArcPacked
public import Level.Count.Base.GateDefectBase
import CollatzPosDens.Characters.FxCharacterNeg

/-!
# A sparse enclosure of the first primitive transforms

Each frequency carries a disk in the complex plane. The center uses
signed integer coordinates and the radius is rounded up. The exact
doubling recurrence transports two disks to a third. If the first disk
exceeds its stipulated radius by E, the new excess is at most E/2.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Seed
open Five.Baby (Point Inside coord)
open ArcInteger CollatzPosDens
open scoped Real ComplexConjugate

def M : ℕ := 10000000000

def base : Point := ⟨M,0,0⟩

def zero (r : ℕ) : Point := ⟨0,0,r⟩

def flip (p : Point) : Point := ⟨p.x,-p.y,p.b⟩

def Fits (p : Point) (b : ℕ) : Prop := p.b ≤ b ∧ Inside p.x p.y (b - p.b)

instance (p : Point) (b : ℕ) : Decidable (Fits p b) := by unfold Fits; infer_instance

def rounded (x y : ℤ) : Point :=
  ⟨x / ((polyD * Orbit.scale : ℕ) : ℤ), y / ((polyD * Orbit.scale : ℕ) : ℤ), 0⟩

def rotate (h : Orbit.Pair) (t : ℕ) : Point :=
  rounded (R48 * (h.x * polyX t - h.y * polyY t)) (R48 * (h.x * polyY t + h.y * polyX t))

def root (x n : ℕ) : Point :=
  rotate (Orbit.packedPhase (x * 65536 / n % 65536)) (fineAngle (x * 65536 % n) n)

def slack (a b c : Point) : ℕ := 2 * c.b - (a.b + b.b + 1)

def Good (n x : ℕ) (a b c : Point) : Prop :=
  a.b + b.b + 1 ≤ 2 * c.b ∧ Inside b.x b.y M ∧
  Near R48 a b (root x n) c (R48 * slack a b c)

instance (n x : ℕ) (a b c : Point) : Decidable (Good n x a b c) := by
  unfold Good
  infer_instance

noncomputable section

def V (a : Point) : ℂ := value M a

def Rad (a : Point) : ℝ := (a.b : ℝ) / M

theorem M_pos : 0 < (M : ℝ) := by norm_num [M]

theorem V_base : V base = 1 := by norm_num [V,base,value,coord,M]

theorem V_zero (b : ℕ) : V (zero b) = 0 := by simp [V,zero,value,coord]

theorem V_flip (a : Point) : V (flip a) = conj (V a) := by simp [V,flip,value,coord]

theorem Rad_flip (a : Point) : Rad (flip a) = Rad a := rfl

theorem Fits.bound {a : Point} {b : ℕ} (h : Fits a b) :
    ‖V a‖ + Rad a ≤ (b : ℝ) / M := by
  rw [V,value,Rad,norm_div,Complex.norm_natCast,← add_div]
  refine div_le_div_of_nonneg_right ?_ M_pos.le
  refine (add_le_add (Inside.norm h.2) le_rfl).trans_eq ?_
  rw [← Nat.cast_add,Nat.sub_add_cancel h.1]

private theorem near_zero {t : ℤ} (ht : 0 < t) (x y : ℤ) :
    (x - t * (x / t)) ^ 2 + (y - t * (y / t)) ^ 2 ≤ (25 * t) ^ 2 := by
  have hx : x - t * (x / t) = x % t := by rw [Int.emod_def]
  have hy : y - t * (y / t) = y % t := by rw [Int.emod_def]
  rw [hx,hy]
  have h (a : ℤ) : (a % t) ^ 2 ≤ t ^ 2 :=
    pow_le_pow_left₀ (Int.emod_nonneg _ ht.ne') (Int.emod_lt_of_pos _ ht).le _
  nlinarith only [h x,h y,sq_nonneg t]

theorem rotate_ok (h : Orbit.Pair) (t : ℕ) : ArcInteger.Round h t (rotate h t) := by
  let D : ℤ := ((polyD * Orbit.scale : ℕ) : ℤ)
  have hd : 0 < D := by unfold D polyD Orbit.scale R48; positivity
  unfold ArcInteger.Round Inside rotate rounded
  dsimp only
  rw [mul_assoc 25 polyD, Nat.cast_mul 25, Nat.cast_ofNat,
    ← sq, ← sq, ← sq]
  exact near_zero hd _ _

theorem root_ok (x n : ℕ) : Rotation x n (root x n) := by
  rw [root,Orbit.packedPhase_eq (Nat.mod_lt _ (by decide : 0 < 65536))]
  exact rotate_ok _ _

theorem Good.bound {s x : ℕ} {a b c : Point} {u v : ℂ} {E : ℝ}
    (h : Good (3 ^ s) x a b c)
    (ha : ‖u - V a‖ ≤ Rad a + E) (hb : ‖v - V b‖ ≤ Rad b) :
    ‖(u + fxChar s x * v) / 2 - V c‖ ≤ Rad c + E / 2 := by
  let w := fxChar s (x : ResidueGroup s)
  let z := root x (3 ^ s)
  have hw : ‖w‖ = 1 := AddChar.norm_apply _ _
  have hre : ‖w - value R48 z‖ ≤ 32 / (R48 : ℝ) := by
    have he : w = circle (2 * π * x / ((3 ^ s : ℕ) : ℝ)) := by
      dsimp only [w]
      rw [fxChar_natCast,circle]
      congr 1
      push_cast
      ring
    rw [he]
    exact (root_ok x (3 ^ s)).bound (by positivity)
  have hV : ‖V b‖ ≤ 1 := by
    rw [V,value,norm_div,Complex.norm_natCast,div_le_one M_pos]
    exact Inside.norm h.2.1
  have h₁ : ‖w * v - V b * value R48 z‖ ≤ Rad b + 32 / (R48 : ℝ) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (w * V b) _).trans ?_
    rw [← mul_sub,mul_comm w (V b),← mul_sub,norm_mul,hw,one_mul,norm_mul]
    exact add_le_add hb ((mul_le_of_le_one_left (norm_nonneg _) hV).trans hre)
  have h₂ : ‖(u + w * v) / 2 - (V a / 2 + V b * value R48 z / 2)‖ ≤
      (Rad a + E + (Rad b + 32 / (R48 : ℝ))) / 2 := by
    rw [← add_div,← sub_div,norm_div,Complex.norm_ofNat,add_sub_add_comm]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ha h₁)) (by norm_num)
  have h₃ := h.2.2.bound (by decide : 0 < M) (by decide : 0 < R48)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₂ h₃).trans ?_)
  rw [slack,Nat.cast_mul,Nat.cast_sub h.1]
  norm_num [Rad,R48,M]
  linarith

open Five.Marked

def Y (d x : ℕ) : ℂ := refLawDft d (-(x : ResidueGroup d))

theorem conjugate (d : ℕ) (x : ResidueGroup d) :
    refLawDft d (-x) = conj (refLawDft d x) := by
  simp only [refLawDft_apply,neg_mul,map_sum,map_mul,Complex.conj_ofReal,← fxChar_neg_eq_conj]

theorem Y_zero (x : ℕ) : Y 0 x = 1 := by
  rw [Y,← dft_one,dft,core_zero]

theorem Y_step (d x : ℕ) : Y (d + 1) (2 * x) =
    (Y (d + 1) x + fxChar (d + 1) x * Y d x) / 2 := by
  have he : (-((2 * x : ℕ) : ResidueGroup (d + 1))) * 2⁻¹ =
      -(x : ResidueGroup (d + 1)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,neg_mul,mul_comm 2,mul_assoc,
      ZMod.mul_inv_of_unit _ (isUnit_two_residueGroup _),mul_one]
  have h := cut_step (d + 1) d (-((2 * x : ℕ) : ResidueGroup (d + 1)))
    (f := fun _ => 1) (fun _ => by simp)
  have hh := core_reduce d 1 (-(x : ResidueGroup (d + 1))) (fun _ => 1)
  rw [pow_one,map_neg,map_natCast] at hh
  rw [he, neg_neg, show shift 1 (fun _ => (1 : ℂ)) = (fun _ => 1) by rfl, hh] at h
  change 2 * dft (d+1) (-((2*x : ℕ) : ResidueGroup (d+1))) (fun _ => 1) =
    dft (d+1) (-(x : ResidueGroup (d+1))) (fun _ => 1) +
    fxChar (d+1) x * dft d (-(x : ResidueGroup d)) (fun _ => 1) at h
  rw [Y,Y,Y,← dft_one,← dft_one,← dft_one,← h,mul_comm (2 : ℂ),mul_div_cancel_right₀ _ (by norm_num)]

def center (n x : ℕ) : ℕ := if 2 * (x % n) < n then x % n else n - x % n

def orient (n x : ℕ) (p : Point) : Point :=
  if 2 * (x % n) < n then p else flip p

def Legal (n x : ℕ) : Prop := 0 < x ∧ 2 * x < n ∧ x % 3 ≠ 0

def back (n x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (n - x) / 2

instance (n x : ℕ) : Decidable (Legal n x) := by unfold Legal; infer_instance

theorem center_legal {d x : ℕ} (hd : 0 < d) (hx : x % 3 ≠ 0) :
    Legal (3 ^ d) (center (3 ^ d) x) := by
  have hp : 0 < 3 ^ d := by positivity
  have hm : 3 ∣ 3 ^ d := dvd_pow_self _ hd.ne'
  have he := Nat.mod_mod_of_dvd x hm
  have ho : (3 ^ d) % 2 = 1 := by
    rw [← Nat.odd_iff]
    exact (by decide : Odd 3).pow
  have ht := Nat.mod_lt x hp
  have h3 := Nat.mod_eq_zero_of_dvd hm
  unfold center Legal
  split <;> omega

theorem back_center {d y : ℕ} (hy : Legal (3 ^ (d + 1)) y) :
    Legal (3 ^ (d + 1)) (back (3 ^ (d + 1)) y) ∧
    center (3 ^ (d + 1)) (2 * back (3 ^ (d + 1)) y) = y := by
  let n := 3 ^ (d + 1)
  have ho : n % 2 = 1 := by
    rw [← Nat.odd_iff]
    exact (by decide : Odd 3).pow
  have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : d + 1 ≠ 0))
  change Legal n y at hy
  change Legal n (back n y) ∧ center n (2 * back n y) = y
  unfold Legal at *
  have hh : 2 * back n y < n := by unfold back; split <;> omega
  rw [center,Nat.mod_eq_of_lt hh]
  unfold back at *
  split_ifs <;> omega

theorem orient_distance (d x : ℕ) (p : Point) :
    ‖Y d x - V (orient (3 ^ d) x p)‖ =
      ‖Y d (center (3 ^ d) x) - V p‖ := by
  have hlt := Nat.mod_lt x (by positivity : 0 < 3 ^ d)
  unfold orient center Y
  split
  · rw [ZMod.natCast_mod x]
  rw [V_flip,Nat.cast_sub hlt.le,ZMod.natCast_self,ZMod.natCast_mod x,zero_sub,neg_neg,
    conjugate,← map_sub,Complex.norm_conj]

theorem orient_rad (n x : ℕ) (p : Point) : Rad (orient n x p) = Rad p := by
  rw [orient]
  split
  · rfl
  exact Rad_flip _

end
end CollatzLocal.Narrow.Seed
end
