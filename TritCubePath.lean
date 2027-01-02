module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The first letter is the first choice in inverse order. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path

def bit (e : Bool) : ℕ := if e then 1 else 0
def move (x : ℕ) (e : Bool) : ℕ := if e then (2*x-1)/3 else 2*x
def legal (x : ℕ) (e : Bool) : Prop := e = false ∨ x%9=2 ∨ x%9=8

def rank : List Bool → ℕ
  | [] => 0
  | e::w => bit e + rank w

def num : List Bool → ℕ
  | [] => 0
  | e::w => 2^w.length * bit e + 3^(bit e) * num w

def walk (x : ℕ) : List Bool → ℕ
  | [] => x
  | e::w => walk (move x e) w

def good (x : ℕ) : List Bool → Prop
  | [] => True
  | e::w => legal x e ∧ good (move x e) w

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (words n).image (List.cons false) ∪ (words n).image (List.cons true)

abbrev Law := ℕ → ℕ → Bool → ℝ

def mass (q : Law) (x : ℕ) : List Bool → ℝ
  | [] => 1
  | e::w => q w.length x e * mass q (move x e) w

structure Valid (q : Law) : Prop where
  nn : ∀ i x e, 0 ≤ q i x e
  total : ∀ i x, q i x false + q i x true = 1
  cap : ∀ i x, 1000 * q i x true ≤ 915
  allow : ∀ i x e, 0 < q i x e → legal x e

theorem mem_words (n : ℕ) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

theorem next_unit {x : ℕ} {e : Bool} (hu : x%3 ≠ 0) (h : legal x e) :
    move x e % 3 ≠ 0 := by
  cases e <;> simp [move,legal] at * <;> omega

theorem affine {x : ℕ} {w : List Bool} (h : good x w) :
    3^(rank w) * walk x w + num w = 2^w.length * x := by
  induction w generalizing x with
  | nil => simp [rank,walk,num]
  | cons b w ih =>
    have he : 3^(bit b)*move x b + bit b = 2*x := by
      have h0 : legal x b := h.1
      cases b <;> simp [legal,bit,move] at *
      omega
    have hb := ih h.2
    simp only [walk,rank,num,List.length_cons,pow_add,pow_succ]
    calc
      _ = 3^(bit b) * (3^(rank w) * walk (move x b) w + num w) + 2^w.length * bit b := by
        simp only [Nat.mul_add]
        ac_rfl
      _ = 2^w.length * (3^(bit b) * move x b + bit b) := by
        rw [hb,Nat.mul_add]
        ac_rfl
      _ = _ := by rw [he,Nat.mul_assoc]

#print axioms mem_words
#print axioms affine
end CollatzLocal.TritCube.Path
end
end
