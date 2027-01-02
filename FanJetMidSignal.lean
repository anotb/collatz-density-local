module
public import FanJetMidStep
public import FanJetMaskData
import Mathlib.Tactic.Linarith

/-! Testing unit rows and rounding five-trit reverse weights. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Jet.Mid
open High
open Batch Frugal
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000

def test (u x : ℕ) : Bool :=
  flags 6561 (u*repeatOnes 6561) x == repeatOnes 6561

def all (u : ℕ) (get : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    if n%3=0 then all u get n else test u (memo get n) && all u get n

theorem test_le {u : ℕ} {f : ℕ → ℕ} (hu : u<high) (hf : ∀ i<6561, f i<high)
    (ht : test u (vec 6561 f)) (j : ℕ) (hj : j<6561) : f j ≤ u := by
  have he : flags 6561 (u*repeatOnes 6561) (vec 6561 f) =
      repeatOnes 6561 := by simpa [test] using ht
  have hv : ∀ i<6561, (fun _ => u) i < high := fun _ _ => hu
  rw [copies,flags_eq hv hf,ones] at he
  have hw : Fits 6561 (fun i => if f i ≤ u then 1 else 0) := by
    intro i _
    dsimp only
    split <;> decide
  have hm := congrArg (fun x => Batch.digit x j) he
  rw [digit_vec hw hj,digit_vec (const_fits (by decide : 1<base)) hj] at hm
  split at hm <;> omega

theorem all_spec {u n : ℕ} {get : ℕ → ℕ} (h : all u get n)
    {r : ℕ} (hr : r<n) (hs : r%3≠0) : test u (get r) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all] at h
    split at h
    · exact ih h (by omega)
    · have h' := Bool.and_eq_true _ _ |>.mp h
      by_cases he : r=n
      · simpa [he,memo_eq] using h'.1
      · exact ih h'.2 (by omega)

theorem certify {t u : ℕ} {f : ℕ → ℕ} (hu : u<high) (hf : ∀ i<4782969, f i<high)
    (hc : all u (packed t f) 729) (x : ℕ) (hx : x<4782969) (hs : x%3 ≠ 0) : f x ≤ u := by
  let r := x%729
  let i := x/729
  have hr : r<729 := Nat.mod_lt _ (by decide)
  have hi : i<6561 := by dsimp [i]; omega
  have h := all_spec hc hr (by dsimp [r]; omega)
  have hf' : ∀ j<6561, f (r+729*(stride t*j%6561)) < high := fun _ _ => hf _ (by omega)
  have hj : High.offset t i < 6561 := Nat.mod_lt _ (by decide)
  have h' := test_le hu hf' h (High.offset t i) hj
  have hk : (stride t*High.offset t i)%6561 = i := Eq.trans (stride_offset t i) (Nat.mod_eq_of_lt hi)
  rw [hk,show r+729*i = x by dsimp [r,i]; omega] at h'
  exact h'

def bias := 2147484672
def share (x : ℕ) : ℕ :=
  (2147483648*maskB x + maskWN x)/(2*maskWN x)

theorem share_le (x : ℕ) : share x ≤ 1073741824 := by
  have hm := mask_sum x
  by_cases h : maskWN x = 0
  · simp [share,h]
  · apply Nat.le_of_lt_succ
    rw [share,Nat.div_lt_iff_lt_mul (by omega)]
    omega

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

theorem limit_scalar {f g : ℕ → ℕ} {p v : ℕ} (hp : p≤1073741824)
    (hf : ∀ i<4782969, f i ≤ v) (hg : ∀ i<4782969, g i ≤ v)
    (x : ℕ) : scalar f g p x ≤ v+3 := by
  have ha := hf (2*x%4782969) (by omega)
  have hb : lifts g ((2*x-1)/3%1594323) ≤ v :=
    Nat.le_of_lt_succ (lift_bound (v:=v+1) (fun i hi => Nat.lt_succ_of_le (hg i hi)) ((2*x-1)/3%1594323) (by omega))
  dsimp only [scalar]
  split
  · have hl := Nat.mul_le_mul_left (1073741824-p) ha
    have hr := Nat.mul_le_mul_left p hb
    have hw := Nat.add_le_add hl hr
    rw [←add_mul,Nat.sub_add_cancel hp] at hw
    unfold numerator
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    omega
  · omega

#print axioms certify
#print axioms blend_majorant
#print axioms limit_scalar
end CollatzLocal.TritCube.Path.Fan.Jet.Mid
end
