module
public import TritCubeTape
public import TritCubeMix
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Predict each code bit from counts on the observed lower bits. The
terminal prefix count is retained throughout the norm estimate. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube
open Finset
set_option maxHeartbeats 1800000

namespace Predict
def cohort (A : Finset ℕ) (r : ℕ → ℕ) (i p : ℕ) : Finset ℕ :=
  A.filter fun x => r x % 2^i = p

def branch (A : Finset ℕ) (r : ℕ → ℕ) (i p : ℕ) (s : Bool) : Finset ℕ :=
  (cohort A r i p).filter fun x => Path.digit (r x) i = s

end Predict
open Predict

def predict (A : Finset ℕ) (r : ℕ → ℕ) (i p : ℕ) : Mix :=
  mixture (branch A r i p false).card (branch A r i p true).card

def traceTape (A : Finset ℕ) (r : ℕ → ℕ) : ℕ → ℕ → Tape
  | 0, _ => Tape.init
  | i+1, p => (traceTape A r i (p%2^i)).step
      (predict A r i (p%2^i)) (Path.digit p i)

private theorem reduce_digit (v i : ℕ) :
    Path.digit (v%2^(i+1)) i = Path.digit v i := by
  simp only [Path.digit, pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem trace_zero (A : Finset ℕ) (r : ℕ → ℕ) (p : ℕ) : traceTape A r 0 p = Tape.init :=
  rfl

theorem trace_step (A : Finset ℕ) (r : ℕ → ℕ) (i v : ℕ) :
    traceTape A r (i+1) (v%2^(i+1)) =
      (traceTape A r i (v%2^i)).step (predict A r i (v%2^i)) (Path.digit v i) := by
  rw [traceTape,reduce_digit,pow_succ,Nat.mod_mul_right_mod]

private theorem total (A : Finset ℕ) (r : ℕ → ℕ) (i p : ℕ) :
    (branch A r i p false).card + (branch A r i p true).card =
      (cohort A r i p).card := by
  simpa [branch] using
    (card_filter_add_card_filter_not (s:=cohort A r i p) (fun x => Path.digit (r x) i = false))

private theorem digit_value (u i : ℕ) :
    (if Path.digit u i then 1 else 0 : ℕ) = u / 2^i % 2 := by
  unfold Path.digit
  rcases Nat.mod_two_eq_zero_or_one (u / 2^i) with h|h <;> simp [h]

private theorem child (A : Finset ℕ) (r : ℕ → ℕ) (i v : ℕ) :
    branch A r i (v%2^i) (Path.digit v i) = cohort A r (i+1) (v%2^(i+1)) := by
  ext x
  simp only [branch,cohort,mem_filter,and_assoc]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨he,hd⟩
    rw [Nat.mod_pow_succ,Nat.mod_pow_succ,← digit_value,← digit_value,he,hd]
  · intro he
    constructor
    · have hp : (r x % 2^(i+1)) % 2^i = (v % 2^(i+1)) % 2^i :=
        congrArg (fun z => z % 2^i) he
      rw [pow_succ,Nat.mod_mul_right_mod,Nat.mod_mul_right_mod] at hp
      exact hp
    · rw [← reduce_digit (r x) i,he,reduce_digit]

private theorem forecast (A : Finset ℕ) (r : ℕ → ℕ) (i v : ℕ) :
    (2 * ((cohort A r (i+1) (v%2^(i+1))).card : ℝ))^2 ≤
      (gain (predict A r i (v%2^i)) (Path.digit v i))^3 *
        ((cohort A r i (v%2^i)).card : ℝ)^2 := by
  let p := v%2^i
  have h := mixture_le (branch A r i p false).card (branch A r i p true).card (Path.digit v i)
  have next : (if Path.digit v i then (branch A r i p true).card
      else (branch A r i p false).card) = (cohort A r (i+1) (v%2^(i+1))).card := by
    rw [← child]
    cases Path.digit v i <;> rfl
  rw [next,← Nat.cast_add,total] at h
  exact h

private theorem trace_count (A : Finset ℕ) (r : ℕ → ℕ) (t v : ℕ) :
    ((2:ℝ)^t)^2 * ((cohort A r t (v%2^t)).card : ℝ)^2 ≤
      (traceTape A r t (v%2^t)).norm^3 * (A.card : ℝ)^2 := by
  induction t with
  | zero =>
    have h₀ : cohort A r 0 (v%2^0) = A := by
      ext y
      rw [cohort,mem_filter,pow_zero,Nat.mod_one,Nat.mod_one,and_iff_left rfl]
    rw [h₀]
    simp [trace_zero,Tape.norm,Tape.init]
  | succ i ih =>
    let g := gain (predict A r i (v%2^i)) (Path.digit v i)
    have hg : 0 ≤ g := sum_nonneg fun a _ =>
      mul_nonneg ((predict A r i (v%2^i)).nn a) (Tape.fee_nn _)
    rw [trace_step,Tape.norm_step]
    calc
      _ = ((2:ℝ)^i)^2 * (2 * ((cohort A r (i+1) (v%2^(i+1))).card : ℝ))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (forecast A r i v) (sq_nonneg _)
      _ = g^3 * (((2:ℝ)^i)^2 * ((cohort A r i (v%2^i)).card : ℝ)^2) := by unfold g; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (pow_nonneg hg 3)
      _ = _ := by unfold g; ring

theorem trace_bound (A : Finset ℕ) (r : ℕ → ℕ) (t x : ℕ) (hx : x ∈ A) :
    ((2:ℝ)^t)^2 ≤ ((traceTape A r t (r x%2^t)).norm)^3 * (A.card : ℝ)^2 := by
  have hm : x ∈ cohort A r t (r x%2^t) := mem_filter.mpr ⟨hx,rfl⟩
  have hn : 1 ≤ (cohort A r t (r x%2^t)).card := card_pos.mpr ⟨x,hm⟩
  have hr : 1 ≤ ((cohort A r t (r x%2^t)).card : ℝ) := by exact_mod_cast hn
  exact (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hr)).trans (trace_count A r t (r x))

#print axioms trace_zero
#print axioms trace_step
#print axioms trace_bound
end CollatzLocal.TritCube
end
end
