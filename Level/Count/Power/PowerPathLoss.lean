module

public import Level.Count.Power.PowerLocalCheck

/-!
# Error along a common doubling orbit

A single step averages two old coefficients and rotates one of them.
After t steps the discarded initial row contributes at most
(3/2)^d (5/6)^t. Each update may replace a disk of radius 2000 integer units by zero.
Rounding the rotation and coordinates adds at most three more units.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerPath
open Five.Baby (Point Inside origin coord)
open PowerLocal ArcInteger CollatzPosDens Five.Marked
open scoped Real

def P : ℕ := 1000000000000

def Active (d t : ℕ) : Prop := 3 ^ d * 5 ^ t < 2 ^ d * 6 ^ t

instance (d t : ℕ) : Decidable (Active d t) := by unfold Active; infer_instance

def cap (d : ℕ) : ℕ := 99 * P * (profile d).d / (100 * (profile d).n) - 2000000

def Room (d q : ℕ) : Prop :=
  ((cap d + 2003000) * 3 ^ q + P * 2 ^ q) * (profile d).n < P * 3 ^ q * (profile d).d

instance (d q : ℕ) : Decidable (Room d q) := by unfold Room; infer_instance

def clipped (c : Point) : Point :=
  if Inside c.x c.y 2000 then origin else c

def update (a b z : Point) : Point :=
  if a.x = 0 ∧ a.y = 0 ∧ b.x = 0 ∧ b.y = 0 then origin else clipped (advance a b z)

noncomputable section

theorem clip_error (a b z : Point) :
    ‖value P (advance a b z) - value P (update a b z)‖ ≤ 2000 / (P : ℝ) := by
  rw [update]
  split
  next h =>
    obtain ⟨hx,hy,hu,hv⟩ := h
    have hz : value P (advance a b z) = 0 := by simp [advance,disk,hx,hy,hu,hv,value,coord]
    rw [hz,value_origin,sub_zero,norm_zero]
    positivity
  rw [clipped]
  split
  next h =>
    rw [value_origin,sub_zero,value,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Inside.norm h) (by positivity)
  rw [sub_self,norm_zero]
  positivity

def H (d t : ℕ) : ℝ := (3 / 2 : ℝ) ^ d * (5 / 6 : ℝ) ^ t

def E (d t : ℕ) : ℝ := H d t + 2003 * (t : ℝ) / P

def Good (d t x : ℕ) (p : Point) : Prop :=
  ‖Seed.Y d x - value P p‖ ≤ E d t ∧ ‖value P p‖ ≤ 3

variable {d t x q : ℕ} {a b c : Point}

theorem active_iff : Active d t ↔ H d t < 1 := by
  rw [H,div_pow,div_pow,div_mul_div_comm,div_lt_one (by positivity)]
  unfold Active
  norm_cast

theorem faded (h : 9 * (d + q) ≤ 4 * t) : H d t ≤ (2 : ℝ) ^ q / 3 ^ q := by
  have hh : (3 / 2 : ℝ) ^ (d + q) * (5 / 6 : ℝ) ^ t ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := 9) (by decide) (by norm_num)
    rw [mul_pow,← pow_mul,← pow_mul,one_pow,Nat.mul_comm (d+q),Nat.mul_comm t]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) h) (by positivity)).trans ?_
    rw [pow_mul,pow_mul,← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  rw [pow_add,mul_right_comm,← H,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hh
  exact (le_div_iff₀ (by positivity)).mpr hh

theorem Room.strict (hr : Room d q) (hd : d ≤ 190) (ht : t ≤ 1000)
    (hq : 9 * (d + q) ≤ 4 * t) (ha : Inside a.x a.y (cap d)) (hg : Good d t x a) :
    ‖Seed.Y d x‖ < C d := by
  have hp : 0 < (P : ℝ) := by norm_num [P]
  have hb : ‖value P a‖ ≤ (cap d : ℝ) / P := by
    rw [value,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (Inside.norm ha) hp.le
  have he : E d t ≤ (2 : ℝ) ^ q / 3 ^ q + 2003000 / (P : ℝ) := by
    unfold E
    refine add_le_add (faded hq) (div_le_div_of_nonneg_right ?_ hp.le)
    exact_mod_cast (show 2003*t ≤ 2003000 by omega)
  refine (norm_le_norm_sub_add _ (value P a)).trans_lt
    ((add_le_add (hg.1.trans he) hb).trans_lt ?_)
  rw [C_eq hd,add_assoc,← add_div,add_comm (2003000 : ℝ),add_comm (_ / _ : ℝ),div_add_div _ _
    hp.ne' (by positivity : (3 : ℝ) ^ q ≠ 0),div_lt_div_iff₀ (by positivity)
      (Nat.cast_pos.mpr (profile_num hd)),mul_comm ((profile d).d : ℝ)]
  unfold Room at hr
  exact_mod_cast hr

theorem Y_bound (d x : ℕ) : ‖Seed.Y d x‖ ≤ 1 := by
  rw [Seed.Y,← dft_one]
  exact Bounded.norm_dft_le_one (fun _ => by simp) _ _

theorem base (t x : ℕ) : Good 0 t x ⟨P,0,0⟩ := by
  have h : value P ⟨P,0,0⟩ = 1 := by norm_num [value,coord,P]
  rw [Good,h,Seed.Y_zero,sub_self,norm_zero,norm_one]
  unfold E H
  constructor
  · positivity
  norm_num

theorem inactive (h : ¬ Active d t) (x : ℕ) : Good d t x origin := by
  rw [Good,value_origin,sub_zero,norm_zero]
  exact ⟨(Y_bound d x).trans ((le_of_not_gt (mt active_iff.mpr h)).trans
    (le_add_of_nonneg_right (by positivity))),by norm_num⟩

theorem Good.transfer (ha : Good (d + 1) t x a) (hb : Good d t x b)
    (hc : Active (d + 1) (t + 1)) (ht : t + 1 ≤ 1000) :
    Good (d + 1) (t + 1) (2*x) (update a b (Seed.root x (3 ^ (d + 1)))) := by
  let w := fxChar (d + 1) (x : ResidueGroup (d + 1))
  let z := Seed.root x (3 ^ (d + 1))
  let v := Seed.Y d x
  let u := Seed.Y (d + 1) x
  let c := advance a b z
  have hw : ‖w‖ = 1 := AddChar.norm_apply _ _
  have hre : ‖w - value R48 z‖ ≤ 32 / (R48 : ℝ) := by
    have he : w = circle (2 * π * x / ((3 ^ (d + 1) : ℕ) : ℝ)) := by
      dsimp only [w]
      rw [fxChar_natCast,circle]
      congr 1
      push_cast
      ring
    rw [he]
    exact (Seed.root_ok x _).bound (by positivity)
  have h₁ : ‖w * v - value P b * value R48 z‖ ≤ E d t + 3 * (32 / (R48 : ℝ)) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (w * value P b) _).trans ?_
    rw [← mul_sub,mul_comm w (value P b),← mul_sub,norm_mul,hw,one_mul,norm_mul]
    exact add_le_add hb.1 (mul_le_mul hb.2 hre (norm_nonneg _) (by norm_num))
  have h₂ : ‖(u + w * v) / 2 - (value P a / 2 + value P b * value R48 z / 2)‖ ≤
      (E (d + 1) t + (E d t + 3 * (32 / (R48 : ℝ)))) / 2 := by
    rw [← add_div,← sub_div,norm_div,Complex.norm_ofNat,add_sub_add_comm]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ha.1 h₁)) (by norm_num)
  have h₃ := (advance_ok a b z).bound (by decide : 0 < P) (by decide : 0 < R48)
  have h₄ : ‖Seed.Y (d + 1) (2*x) - value P c‖ ≤ E (d + 1) (t + 1) - 2000 / (P : ℝ) := by
    rw [Seed.Y_step]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₂ h₃).trans ?_)
    norm_num [E,H,P,R48,pow_succ]
    linarith only
  have h₅ : ‖Seed.Y (d + 1) (2*x) - value P (update a b z)‖ ≤ E (d + 1) (t + 1) := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h₄ (clip_error a b z)).trans_eq (sub_add_cancel _ _))
  refine ⟨h₅,?_⟩
  refine (norm_le_norm_sub_add _ (Seed.Y (d + 1) (2*x))).trans ?_
  rw [norm_sub_rev]
  refine (add_le_add h₅ (Y_bound _ _)).trans ?_
  have he := active_iff.mp hc
  have ht' : ((t+1 : ℕ) : ℝ) ≤ 1000 := by exact_mod_cast ht
  unfold E
  norm_num [P] at ht' ⊢
  linarith only [ht',he]

end
end CollatzLocal.Narrow.PowerPath
end
