module

public import Level.Count.Base.GateBatchFields
public import Level.Descent.Density.Pack

/-! One simultaneous Collatz shortcut with a retrospective guard on its inputs. -/

@[expose] public section
namespace CollatzLocal.Batch
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzPosDens.Level.FixedTime

variable {n : ℕ} {f : ℕ → ℕ}

def Clean (n : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < high

theorem Clean.fits (h : Clean n f) : Fits n f :=
  fun i hi => (h i hi).trans (by decide : high < base)

theorem mask_eq (n : ℕ) : mask n = vec n (fun _ => high) := copies high n

theorem clean_of (hf : Fits n f) (h : vec n f &&& mask n = 0) : Clean n f := by
  rw [mask_eq, vec_mask hf (const_fits (by decide))] at h
  intro i hi
  have hv := vec_vanish h i hi
  rw [top_bit (hf i hi)] at hv
  split at hv
  · exact ((show high ≠ 0 by decide) hv).elim
  · omega

theorem low_eq (hf : Fits n f) :
    low (repeatOnes n) (vec n f) = vec n (fun i => f i % 2) := by
  rw [low, ones, vec_mask hf (const_fits (by decide))]
  exact vec_congr fun _ _ => Nat.and_one_is_mod _

theorem selected {x : ℕ} (h : x < base) :
    x &&& ((base - 1) * (x % 2)) = if x % 2 = 0 then 0 else x := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · simp [e]
  rw [e, mul_one, base_two, Nat.and_two_pow_sub_one_of_lt_two_pow (base_two ▸ h)]
  simp

theorem move_eq (hf : Fits n f) :
    move (vec n f) (low (repeatOnes n) (vec n f)) = vec n (fun i => tmap (f i)) := by
  rw [move, low_eq hf, vec_mul, vec_mask hf]
  · have hm : (vec n f + vec n (fun i => f i % 2)) =
        2 * vec n (fun i => (f i + f i % 2) / 2) := by
      rw [vec_mul, vec_sum]
      exact vec_congr fun _ _ => by omega
    rw [hm, Nat.mul_div_cancel_left _ (by decide), vec_sum]
    refine vec_congr fun i hi => ?_
    rw [selected (hf i hi), tmap]
    split <;> omega
  · intro i _
    change (base - 1) * (f i % 2) < base
    generalize f i = x
    unfold base
    omega

theorem moved (h : Clean n f) : Fits n (fun i => tmap (f i)) := by
  intro i hi
  specialize h i hi
  change tmap (f i) < base
  rw [tmap]
  unfold base high at *
  split <;> omega

end CollatzLocal.Batch
end
