module
public import FanTwinDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a fixed short horizon an attainable rank forces every smaller rank
with a fixed probability. This will recover the final trit in the tail bound. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset
set_option maxHeartbeats 1600000

private theorem down {x : ℕ} {w : List Bool} (hw : good x w)
    (k : ℕ) (hk : k ≤ rank w) :
    ∃ u : List Bool, u.length = w.length ∧ good x u ∧ rank u = k := by
  induction w generalizing x k with
  | nil => exact ⟨[],rfl,trivial,(Nat.eq_zero_of_le_zero hk).symm⟩
  | cons e w ih =>
    by_cases he : bit e ≤ k
    · rw [rank] at hk
      obtain ⟨u,hu,hg,hr⟩ := ih hw.2 (k-bit e) (by omega)
      refine ⟨e::u,by simp [hu],⟨hw.1,hg⟩,?_⟩
      rw [rank,hr,Nat.add_sub_of_le he]
    · have hk0 : k=0 := by cases e <;> simp [bit] at he; omega
      have zeros (n y : ℕ) :
          good y (List.replicate n false) ∧ rank (List.replicate n false) = 0 := by
        induction n generalizing y with
        | zero => exact ⟨trivial,rfl⟩
        | succ n ih =>
          rw [List.replicate_succ,rank]
          exact ⟨⟨Or.inl rfl,(ih _).1⟩,by simp [bit,(ih y).2]⟩
      exact ⟨List.replicate (e::w).length false, by simp, (zeros _ x).1,(zeros _ x).2.trans hk0.symm⟩

private theorem edge_lower {x : ℕ} {e : Bool} (hx : x%3 ≠ 0) (he : legal x e) :
    (608/1000:ℝ)*(132/100)^bit e ≤ 3^bit e * maskP x e := by
  have hy := next_unit hx he
  obtain ⟨ha,hb⟩ := maskH_bounds _ hy
  have hp := maskW_pos _ hy
  cases e with
  | false =>
    simp only [maskP,bit,Bool.false_eq_true,ite_false,pow_zero,one_mul,mul_one,
      sub_div,div_self hp.ne']
    linarith only [hb]
  | true =>
    simp only [maskP,bit,ite_true,pow_one]
    linarith only [ha]

private theorem path_lower {x : ℕ} {w : List Bool} (hx : x%3 ≠ 0) (hw : good x w) :
    (608/1000:ℝ)^w.length * (132/100)^rank w ≤ 3^rank w * edgeProduct maskP x w := by
  induction w generalizing x with
  | nil => simp [rank,edgeProduct]
  | cons e w ih =>
    have h := mul_le_mul (edge_lower hx hw.1) (ih (next_unit hx hw.1) hw.2)
      (by positivity) (by have := maskP_pos _ _ hx hw.1; positivity)
    rw [List.length_cons,rank,edgeProduct,pow_succ,pow_add,pow_add]
    convert h using 1 <;> ring

def atom (k : ℕ) : ℝ := if k=0 then 22/1000 else 30/1000

theorem four_atom {x : ℕ} {w : List Bool} (hx : x%3 ≠ 0) (hw : good x w)
    (hn : w.length = 4) : atom (rank w) ≤ prob maskLaw x w := by
  have h : (1:ℝ)/6 ≤ maskW (walk x w) / maskW x := by
    rw [le_div_iff₀ (maskW_pos x hx)]
    linarith only [maskW_ratio (walk x w) x (walk_unit hx hw)]
  have hw' := path_lower hx hw
  rw [hn] at hw'
  rw [maskFlow.path hx hw,mul_comm (3^rank w : ℝ),mul_assoc]
  refine le_trans ?_ (mul_le_mul h hw' (by positivity) (by linarith only [h]))
  unfold atom
  split
  · rename_i hr
    rw [hr]
    norm_num
  · rename_i hr
    have h1 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 132/100)
      (show 1 ≤ rank w by omega)
    linarith only [h1]

theorem rank_lower {x : ℕ} {w : List Bool} (hx : x%3 ≠ 0) (hw : good x w)
    (hn : w.length = 4) (k : ℕ) (hk : k ≤ rank w) :
    atom k ≤ mean maskLaw x 4 (fun v => if rank v = k then 1 else 0) := by
  obtain ⟨u,hu,hg,hr⟩ := down hw k hk
  have hu' := (mem_words 4 u).mpr (hu.trans hn)
  have h : atom k ≤ prob maskLaw x u * (if rank u=k then 1 else 0) := by
    simpa [hr] using four_atom hx hg (hu.trans hn)
  exact h.trans (single_le_sum (f := fun v =>
    prob maskLaw x v * (if rank v = k then 1 else 0)) (fun v _ =>
      mul_nonneg (prob_nn maskFair x v) (by split <;> norm_num)) hu')

#print axioms four_atom
#print axioms rank_lower
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
