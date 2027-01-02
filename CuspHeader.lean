module
public import Level.Five.GateNarrowHeaderBase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An extension that reuses the last marked position of an existing word. -/
@[expose] public section
namespace CollatzLocal.Fold.Header
open CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {D R d g k h x y : ℕ}

private theorem split_mark (w : BWord) (hw : 0 < ones w) :
    ∃ u v : BWord, w = u ++ true :: v ∧ ones v = 0 := by
  induction w with
  | nil => simp [ones] at hw
  | cons b w ih =>
    by_cases ht : ones w = 0
    · cases b with
      | false =>
        simp only [ones, List.count_cons_of_ne (by decide : false ≠ true)] at hw ht
        omega
      | true => exact ⟨[], w, rfl, ht⟩
    · obtain ⟨u,v,he,hv⟩ := ih (Nat.pos_of_ne_zero ht)
      exact ⟨b :: u,v,by rw [he,List.cons_append],hv⟩

private theorem empty_value (v : BWord) (hv : ones v = 0) : numerator v = 0 := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b with
    | false => exact ih (by simpa [ones] using hv)
    | true => simp [ones] at hv

private theorem lift_shift (hx : x ≡ y [MOD 3 ^ k]) (h s : ℕ) :
    ∃ i < 3 ^ h, x + 3 ^ k * (2 ^ s * i) ≡ y [MOD 3 ^ (k+h)] := by
  have hle : x ≤ 3 ^ (k+h) * x + y :=
    (Nat.le_mul_of_pos_left x (by positivity : 0 < 3 ^ (k+h))).trans (Nat.le_add_right _ _)
  have hd : 3 ^ (k+h) * x + y ≡ y [MOD 3 ^ (k+h)] := Nat.ModEq.modulus_mul_add
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add hle).mp
    (hx.trans (hd.of_dvd (pow_dvd_pow _ (Nat.le_add_right _ _))).symm)
  obtain ⟨e,_,he⟩ := cycle (x:=1) h s (by decide)
  have inv : 2^s * 2^e ≡ 1 [MOD 3^h] :=
    he.of_dvd (pow_dvd_pow _ (Nat.le_add_right _ _))
  have hm : 2^s * ((2^e * j) % 3^h) ≡ j [MOD 3^h] :=
    calc
      _ ≡ 2^s * (2^e * j) [MOD 3^h] := (Nat.mod_modEq _ _).mul_left _
      _ ≡ j [MOD 3^h] := by simpa only [mul_assoc,one_mul] using inv.mul_right j
  refine ⟨(2^e*j)%3^h, Nat.mod_lt _ (by positivity), Nat.ModEq.trans ?_ hd⟩
  rw [hj,pow_add]
  exact (hm.mul_left' _).add_left _

/-- Write the next h ternary digits by replacing the last marked bit.
The new block of length d+1 has g+1 marks and costs d positions and g marks. -/
theorem combine_last (hR : 0 < R) (a : Full D R (R+k))
    (b : Writes (d+1) (g+1) (k+1) h (2^d)) :
    Full (D+d) (R+g) (R+k+h) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  subst R
  intro t ht
  obtain ⟨e,_,he⟩ := cycle (r+k) d ht
  rw [← Nat.succ_eq_add_one, ← Nat.succ_add] at he
  obtain ⟨w,hw,ho,ha⟩ := a (2^e) (fun h2 =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h2))
  obtain ⟨u,z,rfl,hz⟩ := split_mark w (by omega)
  have hu : ones u = r := by
    simp [ones] at ho hz ⊢
    omega
  obtain ⟨i,hi,ht'⟩ := lift_shift ((ha.mul_left _).trans he) h z.length
  obtain ⟨v,hv,hg,hb⟩ := b i hi
  refine ⟨u ++ (v ++ z),?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons,hv] at hw ⊢
    omega
  · simp only [ones,List.count_append] at hu hg hz ⊢
    omega
  refine Nat.ModEq.trans ?_ ht'
  rw [Joined.append_value u (v ++ z), Joined.append_value v z, List.length_append, hv,
    hu, Joined.append_value u (true :: z), hu, List.length_cons, numerator,
    empty_value z hz, mul_zero, add_zero, mul_zero, add_zero]
  have hc := ((hb.mul_left (2^z.length)).mul_left' (3^r)).add_left
    (2^(d+1+z.length)*numerator u)
  rw [← pow_add, show r+(k+1+h)=r.succ+k+h by omega] at hc
  refine Nat.ModEq.trans hc ?_
  unfold Nat.ModEq
  congr 1
  simp only [Nat.succ_eq_add_one,pow_add]
  ring

#print axioms combine_last

end CollatzLocal.Fold.Header
end
