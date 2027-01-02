module
public import FanTidePackDef
public import FanTideReadDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The shifted and signed interval for the first inverse edge. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def orient (up : Bool) (z : ℝ) := if up then z else -z
def directed (up : Bool) (z : ℝ) := (scale:ℝ)/2 * (1 + orient up z)

private theorem roundHi (u d : ℕ) : (u:ℝ)/d ≤ (((u+d-1)/d:ℕ):ℝ) := by
  by_cases h : d=0
  · simp [h]
  apply (div_le_iff₀ (by positivity : 0<(d:ℝ))).2
  have hm := Nat.lt_mul_div_succ (u+d-1) (by omega : 0<d)
  have h' : u ≤ ((u+d-1)/d)*d := by rw [mul_add,mul_one, mul_comm d] at hm; omega
  exact_mod_cast h'

private theorem signed_pow (k : ℕ) :
    (-1:ℝ)^k = if k%2=0 then 1 else -1 := by
  have h : (-1:ℝ)^k = (-1:ℝ)^(2*(k/2)+k%2) := congrArg (fun n => (-1:ℝ)^n) (by omega)
  rw [h,pow_add,pow_mul]
  rcases (show k%2=0 ∨ k%2=1 by omega) with he|he <;> norm_num [he]

private theorem denom_pos_real (k y : ℕ) : 0 < (denom k y:ℝ) := by
  unfold denom; positivity

private theorem chi_ratio (k y : ℕ) (hy : y%3≠0) :
    ((((maskWN y - 2*maskHN y)^k:ℕ):ℝ)/(denom k y:ℝ)) = (Read.chi y)^k := by
  have hh := maskHN_upper y
  have hle : 2*maskHN y ≤ maskWN y := by omega
  have hpos : 0 < maskWN y := (by decide : 0<321940281).trans_le (maskWN_lower y hy)
  have hd : denom k y = maskWN y ^ k := max_eq_right (Nat.one_le_iff_ne_zero.mpr (pow_pos hpos k).ne')
  rw [hd,Nat.cast_pow,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    ←div_pow,Read.chi,maskW,maskH,sub_div,div_self (by positivity : (maskWN y:ℝ)≠0)]

private theorem cand_ratio (k y : ℕ) (hy : y%3≠0) (up e : Bool) :
    (cand k up e y:ℝ)/(denom k y:ℝ) =
      1 + orient up ((Look.sg e * Read.chi y)^k) := by
  have hle : (maskWN y - 2*maskHN y)^k ≤ denom k y :=
    (Nat.pow_le_pow_left (Nat.sub_le _ _) k).trans (le_max_right _ _)
  have hd := (denom_pos_real k y).ne'
  have add : ((denom k y + (maskWN y-2*maskHN y)^k:ℕ):ℝ) / (denom k y:ℝ) =
      1 + (Read.chi y)^k := by
    rw [Nat.cast_add,add_div,div_self hd,chi_ratio k y hy]
  have sub : ((denom k y - (maskWN y-2*maskHN y)^k:ℕ):ℝ) / (denom k y:ℝ) =
      1 - (Read.chi y)^k := by
    rw [Nat.cast_sub hle,sub_div,div_self hd,chi_ratio k y hy]
  rw [Nat.cast_add,Nat.cast_pow] at add
  rw [mul_pow]
  cases e <;> cases up <;> by_cases he : k%2=0 <;>
    simp [cand,Look.sg,orient,he,signed_pow,add,sub,sub_eq_add_neg]

private theorem weighted_ratio (k x : ℕ) (hx : x%3≠0) (up e : Bool) :
    maskLaw x e * (1 + orient up ((Read.B x e)^k)) =
      ((maskWeight x e:ℝ)/maskW x)*((cand k up e (move x e):ℝ)/(denom k (move x e):ℝ)) := by
  rw [←maskLaw_eq x e hx]
  rcases (maskFair.nn x e).eq_or_lt with he|hp
  · rw [←he,zero_mul,zero_mul]
  rw [cand_ratio k _ (next_unit hx (maskFair.action x e hp)),Read.B]

theorem seed_cost (k x : ℕ) (hx : x%3≠0) (up : Bool) :
    directed up (maskLaw x false * Read.B x false ^ k + maskLaw x true * Read.B x true ^ k) ≤
      (seed k up x:ℝ) := by
  have he (a b : ℝ) :
      directed up (maskLaw x false*a + maskLaw x true*b) =
        (scale:ℝ)/2 * (maskLaw x false*(1+orient up a)+maskLaw x true*(1+orient up b)) := by
    rw [directed]
    refine congrArg ((scale:ℝ)/2 * ·) ?_
    cases up <;> simp only [orient,Bool.false_eq_true,↓reduceIte] <;> linarith only [maskFair.total x]
  rw [he,weighted_ratio k x hx up false,weighted_ratio k x hx up true]
  simp only [seed,maskWeight,move,Bool.false_eq_true,↓reduceIte]
  apply le_trans _ (roundHi _ _)
  push_cast
  have h0 := maskW_pos x hx
  have h1 := denom_pos_real k (2*x)
  have h2 := denom_pos_real k ((2*x-1)/3)
  unfold maskW at *
  field_simp
  exact le_of_eq (by ring)

theorem B_mod729 (x : ℕ) (e : Bool) (hx : x%3≠0) : Read.B (x%729) e = Read.B x e := by
  have hm := mask_move_mod729 x e hx
  have hw : maskW (move (x%729) e) = maskW (move x e) := by
    rw [←maskW_mod (move (x%729) e),hm,maskW_mod]
  have hh : maskH (move (x%729) e) = maskH (move x e) := by
    rw [←maskH_mod243 (move (x%729) e),hm,maskH_mod243]
  rw [Read.B,Read.B,Read.chi,Read.chi,hh,hw]

#print axioms seed_cost
#print axioms B_mod729
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
end
end
