module
public import FanMask
public import FanExpectation
import Mathlib.Tactic.Ring

/-! Check all 41 dates and both letters in parallel. Each lane is 50 bits.
The certificate includes a bound on every digit of the residual, so no
borrow or carry can turn a violated lane into a passing comparison. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Initial

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def radix : ℕ := 2^50
def lane (p i : ℕ) := p / radix^i % radix
def mask (w : ℕ) := ((radix^82 - 1)/(radix-1)) * (2^w - 1)
def fits (w p : ℕ) : Prop := p &&& mask w = p

instance (w p : ℕ) : Decidable (fits w p) := by unfold fits; infer_instance

private theorem masks : ∀ i : Fin 82, lane (mask 21) i = 2^21-1 ∧
    lane (mask 49) i = 2^49-1 := by decide +kernel

private theorem fit_digit {p w i : ℕ} (hp : fits w p) (hw : w=21 ∨ w=49)
    (hi : i<82) : lane p i < 2^w := by
  have hm : lane (mask w) i = 2^w-1 := by
    rcases hw with rfl|rfl
    · exact (masks ⟨i,hi⟩).1
    · exact (masks ⟨i,hi⟩).2
  have he : lane (p &&& mask w) i = lane p i &&& lane (mask w) i := by
    simp only [lane,radix,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  rw [show p &&& mask w = p from hp,hm,Nat.and_two_pow_sub_one_eq_mod] at he
  exact he.trans_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))

private theorem succ_lane (p i : ℕ) : lane p (i+1) = lane (p/radix) i := by
  rw [lane,lane,pow_succ',Nat.div_div_eq_div_mul]

private theorem decomp (a b u v r : ℕ) : a*u+b*v+r =
      a*(u%radix)+b*(v%radix)+r%radix +
        radix*(a*(u/radix)+b*(v/radix)+r/radix) := by
    calc
      _ = a*(radix*(u/radix)+u%radix) + b*(radix*(v/radix)+v%radix) +
          (radix*(r/radix)+r%radix) := by rw [Nat.div_add_mod,Nat.div_add_mod,Nat.div_add_mod]
      _ = _ := by ring

private theorem linear (a b u v r i : ℕ)
    (h : ∀ j ≤ i, a*lane u j + b*lane v j + lane r j < radix) :
    lane (a*u+b*v+r) i = a*lane u i + b*lane v i + lane r i := by
  induction i generalizing u v r with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [lane,pow_zero,Nat.div_one] at h0 ⊢
    rw [decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have first := h 0 (Nat.zero_le _)
    simp only [lane,pow_zero,Nat.div_one] at first
    rw [succ_lane,decomp,Nat.add_mul_div_left _ _ (by decide : 0 < radix),
      Nat.div_eq_of_lt first,zero_add,succ_lane,succ_lane,succ_lane]
    apply ih
    intro j hj
    simpa only [succ_lane] using h (j+1) (Nat.succ_le_succ hj)

def test (c p a u b v : ℕ) : Prop :=
  c ≤ 134217728 ∧ a+b ≤ 134217728 ∧
  fits 21 p ∧ fits 21 u ∧ fits 21 v ∧
  a*u+b*v ≤ c*p ∧ fits 49 (c*p-(a*u+b*v))

instance (c p a u b v : ℕ) : Decidable (test c p a u b v) := by
  unfold test; infer_instance

theorem comparison {c p a u b v i : ℕ}
    (h : test c p a u b v) (hi : i<82) :
    a*lane u i + b*lane v i ≤ c*lane p i := by
  rcases h with ⟨hc,hab,hp,hu,hv,hg,hr⟩
  let r := c*p-(a*u+b*v)
  have hl := linear a b u v r i (by
    intro j hj
    have hj' := hj.trans_lt hi
    have l := Nat.mul_le_mul_left a (fit_digit hu (Or.inl rfl) hj').le
    have m := Nat.mul_le_mul_left b (fit_digit hv (Or.inl rfl) hj').le
    have n : lane r j < 2^49 := fit_digit hr (Or.inr rfl) hj'
    unfold radix
    omega)
  have hh : lane (c*p) i = c*lane p i := by
    have hc' := linear c 0 p 0 0 i (by
      intro j hj
      have l := Nat.mul_le_mul_left c (fit_digit hp (Or.inl rfl) (hj.trans_lt hi)).le
      simp only [zero_mul,add_zero,show lane 0 j = 0 by simp [lane]]
      unfold radix
      omega)
    simpa [show lane 0 i = 0 by simp [lane]] using hc'
  rw [show a*u+b*v+r=c*p by unfold r; omega,hh] at hl
  exact (Nat.le_add_right _ _).trans_eq hl.symm

#print axioms comparison

end CollatzLocal.TritCube.Path.Fan.Initial
end
