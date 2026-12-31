module
public import PlusAccess

/-!
# Summing all successful powers of two

At a common entry depth one can sum over physical values. Repeated odd
parts cost at most 2−2/2^I over I adjacent octaves. The proof selects
the smallest successful representative of each odd part and compares
the whole fibre to its geometric series. In one octave there is no loss.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Finset Rise Fourth.Joint CollatzPosDens.Level.FixedTime
open Renew (AllCutoffs Routes Enters mass)

set_option maxHeartbeats 900000
set_option exponentiation.threshold 700000

variable {x y h a I d root b : ℕ} {A B : Finset ℕ}

/-- A fibre of oddPart is lacunary with ratio at least two. -/
theorem double_gap (h : x < y) (he : oddPart x = oddPart y) : 2*x ≤ y := by
  have hx : 2^padicValNat 2 x * oddPart x = x := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hy : 2^padicValNat 2 y * oddPart y = y := Nat.mul_div_cancel' pow_padicValNat_dvd
  rw [he] at hx
  have hj : padicValNat 2 x < padicValNat 2 y := by
    by_contra! h'
    have t := Nat.mul_le_mul_right (oddPart y) (Nat.pow_le_pow_right (by decide : 0 < 2) h')
    rw [hy,hx] at t
    omega
  have t := Nat.mul_le_mul_right (oddPart y)
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show padicValNat 2 x + 1 ≤ padicValNat 2 y from hj))
  rwa [pow_succ',mul_assoc,hx,hy] at t

def rotationCost (I : ℕ) : ℚ := 2-2/2^I

theorem rotationCost_succ (I : ℕ) : rotationCost (I+1) = 1+rotationCost I/2 := by
  unfold rotationCost
  rw [pow_succ]
  field_simp
  ring

theorem rotationCost_nonneg (I : ℕ) : 0 ≤ rotationCost I := by
  induction I with
  | zero => norm_num [rotationCost]
  | succ i ih => rw [rotationCost_succ]; positivity

theorem rotationCost_pos (hi : 0 < I) : 0 < rotationCost I := by
  cases I with
  | zero => omega
  | succ i =>
    have := rotationCost_nonneg i
    rw [rotationCost_succ]
    positivity

private theorem series (I : ℕ) (B : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hs : ∀ z ∈ B, m ≤ z ∧ z < 2^I*m ∧ oddPart z = y) :
    (∑ z ∈ B, (1:ℚ)/z) ≤ rotationCost I / m := by
  induction I generalizing B m with
  | zero =>
    have hb : B = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro z hz
      have := hs z hz
      rw [pow_zero,one_mul] at this
      omega)
    rw [hb,sum_empty]
    exact div_nonneg (rotationCost_nonneg _) (by positivity)
  | succ I ih =>
    rcases eq_empty_or_nonempty B with rfl | hn
    · rw [sum_empty]
      exact div_nonneg (rotationCost_nonneg _) (by positivity)
    let z := B.min' hn
    have hz : z ∈ B := min'_mem B hn
    have lower := (hs z hz).1
    have hp : 0 < z := hm.trans_le lower
    have sub (v : ℕ) (hv : v ∈ B.erase z) :
        2*z ≤ v ∧ v < 2^I*(2*z) ∧ oddPart v = y := by
      obtain ⟨ne,hm'⟩ := mem_erase.mp hv
      obtain ⟨_,hu,he⟩ := hs v hm'
      have ht : z < v := lt_of_le_of_ne (min'_le B v hm') ne.symm
      refine ⟨double_gap ht ((hs z hz).2.2.trans he.symm),?_,he⟩
      rw [pow_succ,mul_assoc] at hu
      exact hu.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lower))
    have hb := ih (B.erase z) (by omega : 0 < 2*z) sub
    calc
      _ = (1:ℚ)/z + ∑ x ∈ B.erase z, (1:ℚ)/x := (add_sum_erase B _ hz).symm
      _ ≤ 1/(z:ℚ) + rotationCost I / ((2*z:ℕ):ℚ) := add_le_add_right hb _
      _ = rotationCost (I+1) / (z:ℚ) := by
        rw [rotationCost_succ]
        push_cast
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (rotationCost_nonneg _) (by positivity)
        (by exact_mod_cast lower)

theorem collect_rotations (ha : Renew.Cut (Receiver h) root A) (hh : 10 ≤ h)
    (hf : 41503751*d ≤ 100000000*a)
    (hs : ∀ z ∈ B, 2^(h+a) ≤ z ∧ z < 2^(h+a+I) ∧ Full z ∧
      ∃ y ∈ A, Enters d (oddPart z) y) :
    ∃ t, Routes (h+a+I) (B.image oddPart) t ∧
      Pool.mass B ≤ rotationCost I * mass (B.image oddPart) t := by
  classical
  have pick (u : ℕ) (hu : u ∈ B.image oddPart) :
      ∃ z ∈ B, oddPart z = u ∧ ∀ v ∈ B, oddPart v = u → z ≤ v := by
    let F := B.filter (fun v => oddPart v = u)
    obtain ⟨v,hv,he⟩ := mem_image.mp hu
    have hp : F.Nonempty := ⟨v,mem_filter.mpr ⟨hv,he⟩⟩
    have hit := mem_filter.mp (min'_mem F hp)
    exact ⟨F.min' hp, hit.1, hit.2,fun i hi eq => min'_le F i (mem_filter.mpr ⟨hi,eq⟩)⟩
  choose! t ht using pick
  refine ⟨t,ha.apart.at_depth (d:=d) (fun _ hy => (ha.good hy).large hh) ?_,?_⟩
  · intro u hu
    obtain ⟨hm,eq,_⟩ := ht u hu
    obtain ⟨hl,hi,hf',y,hy,he⟩ := hs _ hm
    exact ⟨eq,⟨(ha.good hy).entry hh hf le_rfl hl hi he,hf'⟩,y,hy,eq ▸ he⟩
  unfold Pool.mass mass
  rw [← sum_fiberwise_of_maps_to (g:=oddPart)
      (t:=B.image oddPart) (fun _ => mem_image_of_mem oddPart),mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨hm,_,hl⟩ := ht u hu
  have lo := (hs _ hm).1
  rw [← mul_div_assoc,mul_one]
  refine series (y:=u) I _ ((Nat.two_pow_pos _).trans_le lo) ?_
  intro v hv
  obtain ⟨hm',he⟩ := mem_filter.mp hv
  have hi := (hs _ hm').2.1
  rw [add_comm (h+a) I,pow_add] at hi
  exact ⟨hl _ hm' he,hi.trans_le (Nat.mul_le_mul_left _ lo),he⟩

theorem price_rotations (ha : Renew.Cut (Receiver h) root A) (hh : 10 ≤ h)
    (hf : 41503751*d ≤ 100000000*a) (hi : 0 < I)
    (hs : ∀ z ∈ B, 2^(h+a) ≤ z ∧ z < 2^(h+a+I) ∧ Full z ∧
      ∃ y ∈ A, Enters d (oddPart z) y)
    (hp : 5 * rotationCost I ≤ 6 * (2^65416 : ℚ) * Pool.mass B) :
    ∃ t, Routes (h+a+I) (B.image oddPart) t ∧
      5 ≤ 6 * (2^65416 : ℚ) * mass (B.image oddPart) t := by
  obtain ⟨t,ht,hm⟩ := collect_rotations ha hh hf hs
  refine ⟨t,ht,?_⟩
  apply le_of_mul_le_mul_right _ (rotationCost_pos hi)
  refine hp.trans ((mul_le_mul_of_nonneg_left hm (by positivity : (0:ℚ) ≤ 6*2^65416)).trans_eq ?_)
  ring

theorem Certificate.of_rotations (law : Certificate nine 206)
    (ha : Renew.Cut (Receiver h) root A) (hh : 10 ≤ h)
    (hf : 41503751*d ≤ 100000000*a) (hi : 0 < I) (hb : h+a+I ≤ 514144)
    (hs : ∀ z ∈ B, 2^(h+a) ≤ z ∧ z < 2^(h+a+I) ∧ Full z ∧
      ∃ y ∈ A, Enters d (oddPart z) y)
    (hp : 5 * rotationCost I ≤ 6 * (2^65416 : ℚ) * Pool.mass B) : AllCutoffs := by
  obtain ⟨t,ht,hm⟩ := price_rotations ha hh hf hi hs hp
  exact law.of_mass ht hb hm

#print axioms double_gap
#print axioms rotationCost_succ
#print axioms collect_rotations
#print axioms price_rotations
#print axioms Certificate.of_rotations
end CollatzLocal.Narrow.RangePlus
end
