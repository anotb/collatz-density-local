module
public import FanTidePackDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
open Jet.High
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- The rounded dyadic blend pays for the exact ratio without dividing packed lanes. -/
theorem blend_majorant (r a b : ℕ) (ha : a ≤ 6442450944) (hb : b ≤ 6442450944) :
    maskA r*a+maskB r*b ≤ maskWN r*(numerator (share r) a b / 1073741824) := by
  let p := share r
  let c := maskWN r
  have hs : maskA r+maskB r=c := mask_sum r
  have hp : 1073741824-p+p=1073741824 := Nat.sub_add_cancel (share_le _)
  by_cases hc : c=0
  · have hA : maskA r=0 := by omega
    have hB : maskB r=0 := by omega
    simp [hA,hB]
  have hu : 2*c*p ≤ 2147483648*maskB r+c := Nat.mul_div_le _ _
  have hv : 2147483648*maskB r+c < 2*c*(p+1) :=
    Nat.lt_mul_div_succ _ (by omega)
  have h1 : 2147483648*maskB r ≤ 2*c*p+c := by nlinarith only [hv]
  have h2 : 2147483648*maskA r ≤ 2*c*(1073741824-p)+c := by
    nlinarith only [hu,hs,congrArg (fun j => 2*c*j) hp]
  let y := numerator p a b / 1073741824
  have he : (1073741824-p)*a+p*b+3221225472 ≤ 1073741824*y := by
    dsimp [y,numerator]
    omega
  have he' := Nat.mul_le_mul_left (2*c) he
  change _ ≤ c*y
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    have hd' : d≤6442450944 := by omega
    nlinarith only [he',Nat.mul_le_mul_right d h1,Nat.mul_le_mul_left c hd',
      congrArg (fun j => 2*c*a*j) hp,congrArg (fun j => 2147483648*a*j) hs,
      congrArg (fun j => 2147483648*maskB r*j) hd,congrArg (fun j => 2*c*p*j) hd]
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    have hd' : d≤6442450944 := by omega
    nlinarith only [he',Nat.mul_le_mul_right d h2,Nat.mul_le_mul_left c hd',
      congrArg (fun j => 2*c*b*j) hp,congrArg (fun j => 2147483648*b*j) hs,
      congrArg (fun j => 2147483648*maskA r*j) hd,
      congrArg (fun j => 2*c*(1073741824-p)*j) hd]


theorem cand_le (u : ℕ) (up mark : Bool) (y : ℕ) :
    cand u up mark y ≤ 2*denom u y := by
  have hh : (maskWN y - 2*maskHN y)^u ≤ denom u y :=
    (Nat.pow_le_pow_left (Nat.sub_le _ _) u).trans (le_max_right _ _)
  cases mark <;> simp only [cand,Bool.false_eq_true,↓reduceIte] <;> split <;> omega

theorem seed_le (u : ℕ) (up : Bool) (x : ℕ) : seed u up x ≤ 1073741824 := by
  let y := 2*x
  let z := (2*x-1)/3
  let a := maskA x * cand u up false y * denom u z
  let b := maskB x * cand u up true z * denom u y
  let d := 2*maskWN x * denom u y * denom u z
  have hab : a+b ≤ d := by
    dsimp [a,b,d]
    have ha := Nat.mul_le_mul_right (denom u z) (Nat.mul_le_mul_left (maskA x) (cand_le u up false y))
    have hb := Nat.mul_le_mul_right (denom u y) (Nat.mul_le_mul_left (maskB x) (cand_le u up true z))
    refine (Nat.add_le_add ha hb).trans_eq ?_
    rw [← mask_sum x]
    ring
  change (1073741824*(a+b)+d-1)/d ≤ 1073741824
  by_cases hz : d = 0
  · simp [hz]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

theorem logical_le (d u : ℕ) (up : Bool) (t x : ℕ) :
    logical d (params u up) t x ≤ 1073741824 + 3*t := by
  induction t generalizing x with
  | zero => exact seed_le u up _
  | succ t ih =>
    rw [logical]
    dsimp only [params]
    split
    · let p := share (x%243)
      have hp : p ≤ 1073741824 := share_le _
      have hu := ih (2*x%3^d)
      have hv (i : ℕ) : lifts d (logical d (params u up) t) i ≤ 1073741824 + 3*t :=
        max_le (ih _) (max_le (ih _) (ih _))
      have hw := Nat.add_le_add (Nat.mul_le_mul_left (1073741824-p) hu)
        (Nat.mul_le_mul_left p (hv ((2*x-1)/3%3^(d-1))))
      rw [←add_mul,Nat.sub_add_cancel hp] at hw
      unfold p at hw
      unfold numerator
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      change (1073741824-share (x%243))*logical d (params u up) t (2*x%3^d) +
        share (x%243)*lifts d (logical d (params u up) t) ((2*x-1)/3%3^(d-1)) +
        4294967295 < _
      omega
    · exact (ih _).trans (by omega)

#print axioms blend_majorant
#print axioms seed_le
#print axioms logical_le
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
end
