module
public import FanTwinDefs
public import FanExpectation
import Mathlib.Tactic.Ring

/-! Observing one consecutive pair after a fixed prefix. The unused suffix
has total mass one. The phase at the pair comes from the rank of the prefix. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset
set_option maxHeartbeats 1500000

def samplePair (A : Finset ℕ) (r : ℕ → ℕ) (x i : ℕ) :
    ℕ → ℕ → ℕ → List Bool → ℝ
  | k, y, 0, w =>
      Real.log (1 + lift A r i x ((-1:ℝ)^k) y (w.headD false) ((w.drop 1).headD false))
  | _, _, _+1, [] => 0
  | k, y, n+1, v::w => samplePair A r x i (k+bit v) (move y v) n w

private theorem first_two (y t : ℕ) (f : Bool → Bool → ℝ) :
    mean maskLaw y (2+t) (fun w => f (w.headD false) ((w.drop 1).headD false)) =
      mean maskLaw y 2 (fun w => f (w.headD false) ((w.drop 1).headD false)) := by
  rw [show 2+t = t+1+1 by omega]
  simp only [mean_step,List.headD_cons,List.drop_succ_cons,List.drop_zero,expected_const maskFair]

theorem sample_mean (A : Finset ℕ) (r : ℕ → ℕ) (x i n k y t : ℕ) :
    mean maskLaw y (n+(2+t)) (samplePair A r x i k y n) =
      mean maskLaw y n (fun w => mean maskLaw (walk y w) 2
        (samplePair A r x i (k+rank w) (walk y w) 0)) := by
  induction n generalizing k y with
  | zero =>
    have e : ∀ f : List Bool → ℝ, mean maskLaw y 0 f = f [] := by
      intro f
      simp [mean,words,prob,mass]
    rw [Nat.zero_add,e,rank,walk,Nat.add_zero]
    exact first_two y t (fun v u => Real.log (1 + lift A r i x ((-1:ℝ)^k) y v u))
  | succ n ih =>
    rw [show n+1+(2+t) = n+(2+t)+1 by omega,mean_step,
      mean_step maskLaw y n]
    simp only [samplePair,walk,rank,← Nat.add_assoc k]
    rw [ih,ih]
    rfl

/-- i indexes the higher of the two forward bits. The number of earlier
inverse letters is j+n, including any initial prefix outside this word. -/
def atBit (A : Finset ℕ) (r : ℕ → ℕ) (x j k y n i : ℕ) (w : List Bool) : ℝ :=
  if i = 0 ∨ j+n < 71 then 0 else samplePair A r x (i-1) k y n w

def due (A : Finset ℕ) (r : ℕ → ℕ) (x i n : ℕ) : ℝ :=
  if i = 0 ∨ n < 71 then 0 else rebate A r (i-1) n x

theorem bit_mean (A : Finset ℕ) (r : ℕ → ℕ) (x i n t : ℕ) (ht : n+1+i=t) :
    mean maskLaw x t (atBit A r x 0 0 x n i) = due A r x i n := by
  by_cases hi : i = 0 ∨ n < 71
  · rw [show atBit A r x 0 0 x n i = fun _ => 0 by
          funext w; simp only [atBit,Nat.zero_add,ite_eq_left hi],
      expected_const maskFair,due,ite_eq_left hi]
  · rw [show atBit A r x 0 0 x n i = samplePair A r x (i-1) 0 x n by
          funext w; simp only [atBit,Nat.zero_add,ite_eq_right hi],
        show t = n+(2+(i-1)) by omega,sample_mean,due,ite_eq_right hi]
    simp only [Nat.zero_add,rebate]
    rfl

theorem avg_due (A : Finset ℕ) (r : ℕ → ℕ) (i n : ℕ) :
    avg A (fun x => due A r x i n) = cut A r i n := by
  by_cases hi : i = 0 ∨ n < 71
  · simp [due,cut,hi,avg]
  · simp only [due,cut,ite_eq_right hi]

#print axioms sample_mean
#print axioms bit_mean
#print axioms avg_due
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
