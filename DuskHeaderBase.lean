module
public import DuskCertified
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Combining ordered masks with unused positions

A word can be stored without trailing zeros. Its numerator at the nominal
width D is its actual numerator times the missing power of two. When a new
word replaces the final mark, its saving adds to every previous saving.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header.Dusk
open Finset CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {D d R r k p h t i : ℕ}

def scaled (D : ℕ) (w : BWord) : ℕ :=
  2^(D-w.length) * numerator w

private theorem split_mark (w : BWord) (hw : 0 < ones w) :
    ∃ u z : BWord, w = u ++ true :: z ∧ ones z = 0 := by
  induction w with
  | nil => simp [ones] at hw
  | cons b w ih =>
    by_cases ht : ones w = 0
    · cases b with
      | false =>
        have hn : ones (false :: w) = 0 := by
          simpa only [ones,List.count_cons_of_ne (by decide : false ≠ true)] using ht
        omega
      | true => exact ⟨[],w,rfl,ht⟩
    · obtain ⟨u,z,he,hz⟩ := ih (Nat.pos_of_ne_zero ht)
      exact ⟨b :: u,z,by rw [he,List.cons_append],hz⟩

private theorem empty_value (z : BWord) (hz : ones z = 0) : numerator z = 0 := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    cases b with
    | false => exact ih (by simpa [ones] using hz)
    | true => simp [ones] at hz

/-- Each extension has a fixed low residue. Its new high digits enter with
a unit multiplier depending only on the previous word. -/
theorem replace_mark {w : BWord} {c : ℕ} (hw : ones w = r+1)
    (hl : w.length + 4*c ≤ D) :
    ∃ u : BWord, ∀ (v : BWord) (d g k h t i : ℕ),
      ones v = g+1 → v.length+t=d+1 →
      2^t * numerator v ≡ 2^d + 3^(k+1)*i [MOD 3^(k+1+h)] →
      ones (u ++ v) = r+1+g ∧
      (u ++ v).length + 4*(c+t/4) ≤ D+d ∧
      scaled (D+d) (u ++ v) ≡
        2^d * scaled D w + 3^(r+1+k)*(2^(D-(u.length+1))*i) [MOD 3^(r+1+k+h)] := by
  obtain ⟨u,z,rfl,hz⟩ := split_mark w (by omega)
  have hu : ones u = r := by
    simp only [ones,List.count_append,List.count_cons_self] at hw hz ⊢
    omega
  rw [List.length_append,List.length_cons] at hl
  let e := D-(u.length+1)
  have old : scaled D (u ++ true :: z) = 2^e * (2*numerator u + 3^r) := by
    rw [scaled,Joined.append_value,List.length_append,List.length_cons,numerator,
      hu,empty_value z hz,mul_zero,add_zero]
    rw [show e = (D-(u.length+(z.length+1)))+z.length by unfold e; omega]
    simp only [pow_add]
    ring
  refine ⟨u,?_⟩
  intro v d g k h t i hv hv' hs
  refine ⟨?_,?_,?_⟩
  · simp only [ones,List.count_append] at hu hv ⊢
    omega
  · rw [List.length_append]
    omega
  have new : scaled (D+d) (u ++ v) =
      2^e * (2^(d+1)*numerator u + 3^r*(2^t*numerator v)) := by
    rw [scaled,Joined.append_value,List.length_append,hu,
      show D+d-(u.length+v.length) = e+t by unfold e; omega,← hv']
    simp only [pow_add]
    ring
  have eq := ((hs.mul_left' (3^r)).add_left (2^(d+1)*numerator u)).mul_left (2^e)
  rw [← pow_add,show r+(k+1+h)=r+1+k+h by omega] at eq
  rw [new,old]
  refine eq.trans ?_
  unfold Nat.ModEq
  congr 1
  change _ = 2^d*(2^e*(2*numerator u+3^r))+3^(r+1+k)*(2^e*i)
  simp only [pow_add]
  ring

/-- Recover the previous label first, then cancel its multiplier. -/
theorem split_code {a b x y j : ℕ} (hi : i < 3^h) (hj : j < 3^h)
    (he : 2^d*a+3^p*(2^x*i) ≡ 2^d*b+3^p*(2^y*j) [MOD 3^(p+h)])
    (same : a ≡ b [MOD 3^p] → a=b ∧ x=y) :
    a ≡ b [MOD 3^p] ∧ i=j := by
  have ht := he.of_dvd (pow_dvd_pow 3 (Nat.le_add_right p h))
  have hz : 2^d*a ≡ 2^d*b [MOD 3^p] := by
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using ht
  have hab := Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 2 by decide).pow_left p |>.pow_right d) hz
  refine ⟨hab,?_⟩
  obtain ⟨rfl,rfl⟩ := same hab
  rw [pow_add] at he
  have hd := Nat.ModEq.mul_left_cancel' (by positivity : 3^p ≠ 0) (he.add_left_cancel' _)
  exact (Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 2 by decide).pow_left h |>.pow_right x) hd).eq_of_lt_of_lt hi hj

#print axioms replace_mark
#print axioms split_code
end CollatzLocal.Fold.Header.Dusk
end
