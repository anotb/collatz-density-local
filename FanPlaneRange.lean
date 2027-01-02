module
public import FanPlane

/-! Separate kernel decisions on contiguous intervals of row addresses. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Plane
open Batch
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def band (d : Depth) (get : ℕ → ℕ) (table : ℕ → Coeff) (lo hi a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => checkRow d get (table ((a+n)%729)) lo hi (a+n) && band d get table lo hi a n

def Valid (d : Depth) (get : ℕ → ℕ) (table : ℕ → Coeff) (lo hi a b : ℕ) : Prop :=
  ∀ r, a ≤ r → r < b → checkRow d get (table (r%729)) lo hi r

variable {d : Depth} {get : ℕ → ℕ} {table : ℕ → Coeff} {lo hi a b m : ℕ}

theorem part (a n : ℕ) (h : band d get table lo hi a n) :
    Valid d get table lo hi a (a+n) := by
  induction n with
  | zero => intro r hr hs; omega
  | succ n ih =>
    rw [band,Bool.and_eq_true] at h
    intro r hr hs
    by_cases he : r=a+n
    · exact he.symm ▸ h.1
    · exact ih h.2 r hr (by omega)

theorem Valid.join (u : Valid d get table lo hi a m) (v : Valid d get table lo hi m b) :
    Valid d get table lo hi a b := by
  intro r hr hs
  by_cases he : r<m
  · exact u r hr he
  · exact v r (by omega) hs

theorem Valid.checked (u : Valid d get table lo hi 0 (pitch d))
    (hl : lo<high) (hh : hi<high) : check d get table lo hi := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨hl,hh⟩,?_⟩
  suffices h : ∀ k≤pitch d, scan d get table lo hi k by exact h _ le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan,Bool.and_eq_true]
    exact ⟨u _ (Nat.zero_le _) hk,ih (by omega)⟩

#print axioms Valid.checked
#print axioms part
end CollatzLocal.TritCube.Path.Fan.Plane
end
