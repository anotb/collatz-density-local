module

public import Level.Five.GateNarrowErrorCollision
public import Level.Five.HeadBoundSum
import all Level.Five.HeadStop

/-! A count-sensitive stopped potential for the binary head.

At length H we pay the collision energy with weight
1 + (2d-H-60)^2/H. This allows the Fourier continuation to use the
reciprocal weight instead of a full count window at equal cost. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {H n : ℕ} {w : BWord}

noncomputable def tax (H d : ℕ) : ℝ := 1 + (2*(d:ℝ)-H-60)^2/H

theorem tax_pos (H d : ℕ) : 0 < tax H d := by unfold tax; positivity

namespace Head

private noncomputable def balance (w : BWord) : ℝ := 535 + 12*(w.length:ℝ) - 19*ones w
private noncomputable def shift (w : BWord) : ℝ := (ones w:ℝ) - w.length/2 - 30

private theorem funded (h : HeadSafe (2^44) w) : 7 ≤ balance w := by
  have h' := h.weight_lt
  rw [bwt] at h'
  push_cast at h'
  rw [div_lt_iff₀ (by positivity),← pow_add] at h'
  have he : (2:ℝ)^(19*ones w) < 2^(12*(44+w.length)) := by
    rw [pow_mul, Nat.mul_comm 12, pow_mul]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ h' (by positivity) (by decide : 12 ≠ 0))
    rw [← pow_mul (3:ℝ),Nat.mul_comm (ones w) 12,pow_mul (3:ℝ)]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have ha : 19 * ones w < 12 * (44+w.length) := by
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp he
  have hb : (19:ℝ)*ones w < 12*(44+(w.length:ℝ)) := by exact_mod_cast ha
  unfold balance
  linarith only [hb]

private noncomputable def bank (h n r x a b : ℝ) : ℝ :=
  let f := r^2 + (2*h-n)/4
  (9/2 + 9*a)*f + b*x*(f+(x/9+25/27)*r + x^2/243 + 23*x/486 + 83/486 + 1)

private theorem capital {h n r x a b : ℝ} (hn : n ≤ 2*h) (hx : 0 ≤ x)
    (hb : 0 ≤ b) :
    (9/2 + 9*a)*(r^2 + (2*h-n)/4) ≤ bank h n r x a b := by
  have h₀ : 0 ≤ (2*h-n)/4 := div_nonneg (sub_nonneg.mpr hn) (by norm_num)
  have h₁ : 0 ≤ r^2 + (2*h-n)/4 + (x/9+25/27)*r + x^2/243 +
      23*x/486 + 83/486 + 1 := by
    linarith only [h₀, sq_nonneg (r + x/18 + 25/54),sq_nonneg (x-2)]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hb hx) h₁)

private theorem fair (h n r x a b : ℝ) :
    bank h (n+1) (r+1/2) (x-7) (a+b*(1/2)) (b*(3/2)) +
    bank h (n+1) (r-1/2) (x+12) a (b*(1/2)) = 2 * bank h n r x a b - 9*b/2 := by
  unfold bank
  ring

private noncomputable def reserve (H : ℕ) (w : BWord) : ℝ :=
  bank H w.length (shift w) (balance w) (boff w) (bwt w)

private theorem top (H : ℕ) (w : BWord) :
    reserve H (w ++ [true]) + reserve H (w ++ [false]) = 2 * reserve H w - 9*(bwt w:ℝ)/2 := by
  have ht : (boff (w ++ [true]) : ℝ) = (boff w : ℝ) + (bwt w : ℝ) * (1 / 2) := by
    rw [boff_append]
    norm_num [boff]
  have hf : (boff (w ++ [false]) : ℝ) = (boff w : ℝ) := by
    rw [boff_append]
    norm_num [boff]
  have et : balance (w ++ [true]) = balance w - 7 := by
    simp [balance,ones]
    ring
  have ef : balance (w ++ [false]) = balance w + 12 := by
    simp [balance,ones]
    ring
  have st : shift (w ++ [true]) = shift w + 1/2 := by
    simp [shift,ones]
    ring
  have sf : shift (w ++ [false]) = shift w - 1/2 := by
    simp [shift,ones]
    ring
  unfold reserve
  rw [ht,hf,weight_true,weight_false,et,ef,st,sf]
  simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
  exact fair _ _ _ _ _ _

private theorem solvent (hw : w.length ≤ H) (hx : 0 ≤ balance w) : 0 ≤ reserve H w := by
  have hn : (w.length:ℝ) ≤ 2*(H:ℝ) := by exact_mod_cast (by omega : w.length ≤ 2*H)
  refine le_trans ?_ (capital (r := shift w) (a := (boff w:ℝ)) hn hx (weight_pos w).le)
  have ha : (0:ℝ) ≤ boff w := by exact_mod_cast boff_nonneg w
  have hb : 0 ≤ 2*(H:ℝ)-w.length := sub_nonneg.mpr hn
  positivity

private theorem solvency (hw : w.length < H) (h : HeadSafe (2^44) w) (c : Bool) :
    0 ≤ reserve H (w ++ [c]) := by
  apply solvent (by simp; omega)
  have hx := funded h
  unfold balance at *
  cases c <;> simp [ones] at * <;> linarith

private theorem tree (f : BWord → ℝ)
    (hf : ∀ w : BWord, w.length < H → f (w ++ [true]) + f (w ++ [false]) ≤ 2 * f w)
    (m : ℕ) (w : BWord) (hw : w.length + m = H) :
    (∑ z ∈ allWords m, f (w ++ z)) ≤ 2 ^ m * f w := by
  induction m generalizing w with
  | zero => simp [allWords]
  | succ m ih =>
    have hi : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
      intro p q he
      simp only [List.cons.injEq] at he
      exact Prod.ext he.1 he.2
    rw [allWords, sum_image (fun _ _ _ _ he => hi he), sum_product, Fintype.sum_bool]
    have h := add_le_add (ih (w ++ [true]) (by simp; omega)) (ih (w ++ [false]) (by simp; omega))
    simp only [List.append_assoc, List.singleton_append] at h
    refine h.trans ?_
    rw [← mul_add, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf w (by omega)) (by positivity)

open Classical in
private theorem stopped (H : ℕ) :
    (∑ w ∈ safeHeads (2^44) H, reserve H w) ≤ 2^H * reserve H [] := by
  let g := fun w => if HeadSafe (2^44) w then reserve H w else 0
  have hf (w : BWord) (hw : w.length < H) : g (w ++ [true]) + g (w ++ [false]) ≤ 2*g w := by
    by_cases h : HeadSafe (2^44) w
    · have hh (c : Bool) : g (w ++ [c]) ≤ reserve H (w ++ [c]) := by
        unfold g
        split
        · exact le_rfl
        exact solvency hw h c
      rw [show g w = reserve H w by simp [g,h]]
      refine (add_le_add (hh true) (hh false)).trans ?_
      rw [top]
      exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (weight_pos w).le) (by norm_num))
    simp [g,headSafe_snoc,h]
  have hb : HeadSafe (2^44) [] := headSafe_nil.mpr (by norm_num)
  have ht := tree g hf H [] (by simp)
  simpa only [safeHeads,sum_filter,g,List.nil_append,ite_eq_left hb] using ht

private theorem terminal (hh : 19000 ≤ H) (hw : w ∈ safeHeads (2^44) H) :
    (9*(H:ℝ)/8) * (tax H (ones w) * (1 + 2*(boff w:ℝ))) ≤ reserve H w := by
  obtain ⟨hl,hs⟩ := mem_safeHeads.mp hw
  have hx : 0 ≤ balance w := (by norm_num : (0:ℝ) ≤ 7).trans (funded hs)
  have hn : (w.length:ℝ) ≤ 2*(H:ℝ) := by exact_mod_cast (by omega : w.length ≤ 2*H)
  have hH : (0:ℝ) < H := Nat.cast_pos.mpr (by omega)
  refine le_trans (le_of_eq ?_) (capital (r := shift w) (a := (boff w:ℝ)) hn hx (weight_pos w).le)
  rw [tax,shift,hl]
  field_simp
  ring

private theorem budget (hh : 19000 ≤ H) : reserve H [] ≤ (9*(H:ℝ)/8) * 250 := by
  have hH : (19000:ℝ) ≤ H := by exact_mod_cast hh
  simp [reserve,bank,shift,balance,boff,ones]
  linarith only [hH]

theorem cost (hh : 19000 ≤ H) {V : Finset BWord} (hv : V ⊆ safeHeads (2^44) H) :
    (∑ w ∈ V, tax H (ones w) * (1 + 2*(boff w:ℝ))) / 2^H ≤ 250 := by
  have hH : (0:ℝ) < H := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 9*(H:ℝ)/8 by positivity)
  rw [mul_sum]
  refine (sum_le_sum fun w hw => terminal hh (hv hw)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hv ?_).trans ((stopped H).trans ?_)
  · intro w hw _
    obtain ⟨hl,hs⟩ := mem_safeHeads.mp hw
    exact solvent hl.le ((by norm_num : (0:ℝ) ≤ 7).trans (funded hs))
  exact (mul_le_mul_of_nonneg_left (budget hh) (by positivity : (0:ℝ) ≤ 2^H)).trans_eq
    (by ring)

theorem energy (hh : 19000 ≤ H) {V : Finset BWord} (hs : 3 ^ n ≤ 2 ^ H)
    (hv : V ⊆ safeHeads (2^44) H) (J : Finset ℕ) :
    ∑ d ∈ J, tax H d * residueAvg n (fun y => headDensity n H V d y ^ 2) ≤ 250 := by
  have hV : V ⊆ allWords H := fun _ hw => mem_allWords.mpr (mem_safeHeads.mp (hv hw)).1
  refine le_trans (sum_le_sum fun d _ =>
    mul_le_mul_of_nonneg_left (headDensity_square hs hV d) (tax_pos H d).le) ?_
  have he (d : ℕ) :
      tax H d * ((∑ w ∈ V with ones w = d, (1 + 2*(boff w:ℝ))) / 2^H) =
        (∑ w ∈ V with ones w = d, tax H (ones w) * (1 + 2*(boff w:ℝ))) / 2^H := by
    rw [← mul_div_assoc,mul_sum]
    exact congrArg (· / (2:ℝ)^H) (sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2])
  simp only [he,← sum_div]
  rw [sum_fiberwise_eq_sum_filter]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (cost hh hv)
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => ?_
  have hb : (0:ℝ) ≤ boff w := by exact_mod_cast boff_nonneg w
  exact mul_nonneg (tax_pos _ _).le (by positivity)

#print axioms cost
#print axioms energy

end Head
end CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward
end