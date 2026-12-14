module

public import Level.Count.Power.PowerRange

/-!
# Angular and dyadic partitions of the guarded numerator range

The predicate Q may select any set of conductors and odd numerators.
A node can split its real interval or ask for one more dyadic digit.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard
open CollatzPosDens PowerLocal Five.Marked

structure Trial (s u : ℕ) (a : ℤ) (B : ℝ) : Prop where
  low : 22 ≤ s
  high : s ≤ 190
  pos : 0 < a
  odd : Odd a
  center : 2 ^ (u+1) * a ≤ (3 : ℤ) ^ s
  unit : IsUnit (a : ResidueGroup s)
  budget : Budget s B

def Face (Q : ℕ → ℤ → Prop) (u h b l d : ℕ) : Prop :=
  ∀ s a B, Trial s u a B → Q s a → (2 : ℤ) ^ h ∣ a + b * 3 ^ s →
    |(d : ℝ) * ((2 : ℝ) ^ u * a / 3 ^ s) - l| ≤ 1 →
      ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ < C s * B

variable {Q : ℕ → ℤ → Prop} {u h b l d s H : ℕ} {a : ℤ} {B : ℝ}

theorem Trial.future (e : Trial s u a B) (t j : ℕ) :
    ‖Narrow.future 1 (-(2 ^ u * (a : ResidueGroup s))) t j‖ ≤ arcPrice C 1 s j * B := by
  have hx := (((isUnit_two_residueGroup s).pow u).mul e.unit).neg
  rcases lt_or_ge j s with hj | hj
  · rw [future_before _ _ _ _ hj.le,one_pow,one_mul,arcPrice,ite_eq_left hj]
    simp only [clock,one_pow,dft_one]
    exact e.budget.2 _ (Nat.sub_le s j) _ ((unit_shift hx t).map _)
  rw [future_after _ _ _ _ hj,arcPrice,ite_eq_right (not_lt.mpr hj)]
  norm_num [after]
  exact e.budget.1

theorem Face.halves (hl : 0 < l) (h₁ : Face Q u h b (2*l-1) (2*d))
    (h₂ : Face Q u h b (2*l+1) (2*d)) : Face Q u h b l d := by
  intro s a B e hq hb ha
  let θ := (2 : ℝ) ^ u * a / 3 ^ s
  change |(d : ℝ) * θ - l| ≤ 1 at ha
  rw [abs_le] at ha
  rcases le_total ((d : ℝ) * θ) l with hx | hx
  · refine h₁ _ _ _ e hq hb ?_
    change |((2*d : ℕ) : ℝ) * θ - ((2*l-1 : ℕ) : ℝ)| ≤ 1
    rw [abs_le,Nat.cast_sub (by omega : 1 ≤ 2*l)]
    push_cast
    constructor <;> linarith
  refine h₂ _ _ _ e hq hb ?_
  change |((2*d : ℕ) : ℝ) * θ - ((2*l+1 : ℕ) : ℝ)| ≤ 1
  rw [abs_le]
  push_cast
  constructor <;> linarith

theorem Face.lift (h₁ : Face Q u (h+1) b l d)
    (h₂ : Face Q u (h+1) (b+2^h) l d) : Face Q u h b l d := by
  intro s a B e hq hb ha
  obtain ⟨m,hm⟩ := hb
  rcases Int.even_or_odd m with he | ho
  · obtain ⟨p,hp⟩ := he
    refine h₁ _ _ _ e hq ⟨p,?_⟩ ha
    rw [hm,hp,pow_succ]
    ring
  obtain ⟨p,hp⟩ := ho.add_odd (show Odd ((3 : ℤ)^s) from (by decide : Odd (3 : ℤ)).pow)
  refine h₂ _ _ _ e hq ⟨p,?_⟩ ha
  push_cast
  rw [pow_succ (2 : ℤ) h]
  linear_combination hm + (2 : ℤ) ^ h * hp

theorem Face.common (hh : 1 ≤ H)
    (hc : ∀ i < 2^(H-1), Face Q u H (2*i+1) l d) : Face Q u 1 1 l d := by
  induction H,hh using Nat.le_induction with
  | base => exact hc 0 (by decide)
  | succ H hh ih =>
    have ht : 2^H = 2^(H-1) * 2 := by rw [← pow_succ,Nat.sub_add_cancel hh]
    apply ih
    intro i hi
    apply Face.lift
    · exact hc i (by rw [Nat.add_sub_cancel,ht]; omega)
    rw [show 2*i+1+2^H = 2*(i+2^(H-1))+1 by omega]
    exact hc _ (by rw [Nat.add_sub_cancel,ht]; omega)

theorem Face.close (f : Face Q u 1 1 1 4) (e : Trial s u a B) (hq : Q s a) :
    ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ < C s * B := by
  have hp := e.pos
  let θ := (2 : ℝ) ^ u * a / 3 ^ s
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hu : θ ≤ 1 / 2 := by
    have hd : (2 : ℝ) ^ (u+1) * a ≤ 3 ^ s := by exact_mod_cast e.center
    rw [pow_succ] at hd
    unfold θ
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_right_comm]
    exact hd
  refine f _ _ _ e hq ?_ ?_
  · obtain ⟨p,he⟩ := e.odd.add_odd (show Odd ((3 : ℤ)^s) from (by decide : Odd (3 : ℤ)).pow)
    refine ⟨p,?_⟩
    rw [Nat.cast_one,one_mul,pow_one,he,two_mul]
  change |((4 : ℕ) : ℝ) * θ - ((1 : ℕ) : ℝ)| ≤ 1
  rw [abs_le]
  norm_num
  constructor <;> linarith

end CollatzLocal.Narrow.PowerGuard
end
