module
public import DuskDefs
public import DuskCertified

/-!
# Interpreting the checked gap packets

The low field of a record stores the number of zeroes after the last mark.
Prepending its preceding marks is evaluated by appending one final mark
and shifting, exactly the Horner rule for the inverse numerator. The leading
power in this numerator bounds the duration without storing a second length.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header.Dusk
open CollatzPosDens.Level.FixedTime

variable {D r k h w p n z H : ℕ}

private theorem grow {d a : ℕ} (ha : Realizes d r p a) :
    Realizes (d + 1) (r + 1) p (3 ^ r + 2 * a) := by
  obtain ⟨word, hl, hw, hv⟩ := ha
  refine ⟨word ++ [true], by simp [hl], ?_, ?_⟩
  · simpa [ones] using hw
  rw [Joined.append_value, hw, add_comm (3 ^ r)]
  simpa [numerator] using (hv.mul_left 2).add_right (3 ^ r)

private theorem read (r : ℕ) (w z p : ℕ) :
    ∃ d, 2 ^ d ≤ 2 * gaps w r z + 1 ∧ Realizes d r p (gaps w r z) := by
  induction r generalizing z with
  | zero => exact ⟨0, by simp [gaps], [], rfl, rfl, Nat.ModEq.rfl⟩
  | succ r ih =>
    obtain ⟨d, hd, hw⟩ := ih (Nat.shiftRight z w)
    let e := tail w z
    let a := gaps w r (Nat.shiftRight z w)
    have hv : gaps w (r + 1) z = (3 ^ r + 2 * a) * 2 ^ e := by
      rw [gaps, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      rfl
    rw [hv]
    refine ⟨d + 1 + e, ?_, (grow hw).shift e⟩
    have ht : 2 ^ d ≤ 3 ^ r + 2 * a := by
      have hs : 0 < 3 ^ r := by positivity
      change 2 ^ d ≤ 2 * a + 1 at hd
      omega
    calc
      2 ^ (d + 1 + e) = 2 * (2 ^ d * 2 ^ e) := by
        rw [pow_add, pow_succ]
        ring
      _ ≤ 2 * ((3 ^ r + 2 * a) * 2 ^ e) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ht)
      _ ≤ _ := Nat.le_add_right ..

private theorem stamp_eq (e : ℕ) : stamp e = (2:ℕ)^(112*(e/4)) := by
  rw [stamp, Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]
  rfl

private theorem fit (hr : 0 < r) (hv : gaps w r z < 2 ^ D) :
    ∃ u : BWord, ones u = r ∧ u.length + tail w z = D ∧
      2^(tail w z) * numerator u ≡ gaps w r z [MOD 3^p] := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨d, hd, hw⟩ := read r w (Nat.shiftRight z w) p
  let e := tail w z
  let a := gaps w r (Nat.shiftRight z w)
  have hs : gaps w (r+1) z = (3^r + 2*a) * 2^e := by
    rw [gaps, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    rfl
  rw [hs] at hv ⊢
  have ht : 2 ^ d ≤ 3 ^ r + 2 * a := by
    have hp : 0 < 3 ^ r := by positivity
    change 2 ^ d ≤ 2 * a + 1 at hd
    omega
  have he : d + e < D := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) hv
  obtain ⟨u,hu,ho,hm⟩ := (grow hw).pad (d:=D-e) (by omega)
  refine ⟨u,ho,by change u.length + e = D; omega,?_⟩
  rw [mul_comm (3^r + 2*a)]
  exact hm.mul_left _

private theorem scan_sound {x q A : ℕ} (hr : 0 < r)
    (hc : scan w r (2^D) (3^p) q H n x z A = true) :
    ∃ t : ℕ → ℕ, (∀ i < n, ∃ u : BWord, ones u = r ∧ u.length + t i = D ∧
      2^(t i) * numerator u ≡ x + q*i [MOD 3^p]) ∧
      A + (∑ i ∈ Finset.range n, (2:ℕ)^(112*(t i / 4))) = H := by
  induction n generalizing x z A with
  | zero =>
    refine ⟨fun _ => 0,fun i hi => (Nat.not_lt_zero i hi).elim,?_⟩
    simpa [scan, Nat.beq_eq] using hc
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
    obtain ⟨t,ht,hT⟩ := ih hc.2
    let T : ℕ → ℕ
      | 0 => tail w z
      | j+1 => t j
    refine ⟨T,?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.mul_zero,Nat.add_zero]
        obtain ⟨u,ho,hl,hm⟩ := fit (p:=p) hr hc.1.1
        have hx : gaps w r z % 3^p = x := hc.1.2
        refine ⟨u,ho,hl,?_⟩
        rw [← hx]
        exact hm.trans (Nat.mod_modEq _ _).symm
      | succ i =>
        rw [Nat.mul_succ,Nat.add_comm (q*i),← Nat.add_assoc]
        exact ht i (Nat.lt_of_succ_lt_succ hi)
    · change A + stamp (tail w z) + _ = H at hT
      rw [stamp_eq, Nat.add_assoc, Nat.add_comm ((2:ℕ)^_)] at hT
      rw [Finset.sum_range_succ']
      exact hT

/-- The labels in one interval have representatives with the recorded total. -/
theorem Covered.realize (hr : 0 < r) (hc : Covered D r k h z p n H) :
    ∃ t : ℕ → ℕ, (∀ i < n, ∃ u : BWord, ones u = r ∧ u.length + t i = D ∧
      2^(t i) * numerator u ≡ z % (3^k) + 3^k * (p+i) [MOD 3^(k+h)]) ∧
      (∑ i ∈ Finset.range n, (2:ℕ)^(112*(t i / 4))) = H := by
  induction hc with
  | @chunk p n H w payload ok =>
    simp only [packet, Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at ok
    obtain ⟨t,ht,hT⟩ := scan_sound hr ok
    refine ⟨t,?_, (Nat.zero_add _).symm.trans hT⟩
    intro i hi
    rw [Nat.mul_add, ← Nat.add_assoc]
    exact ht i hi
  | @join p n m H J _ _ ih ik =>
    obtain ⟨u,hu,hU⟩ := ih
    obtain ⟨v,hv,hV⟩ := ik
    let t := fun i => if i<n then u i else v (i-n)
    refine ⟨t,?_,?_⟩
    · intro i hi
      by_cases hl : i < n
      · rw [show t i = u i from ite_eq_left hl]
        exact hu i hl
      rw [show t i = v (i-n) from ite_eq_right hl, show p + i = p + n + (i - n) by omega]
      exact hv _ (by omega)
    rw [Finset.sum_range_add]
    congr 1
    · refine Eq.trans ?_ hU
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show t i = u i from ite_eq_left (Finset.mem_range.mp hi)]
    · refine Eq.trans ?_ hV
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show t (n+i) = v i by simp [t]]

#print axioms Covered.realize
end CollatzLocal.Fold.Header.Dusk
end
