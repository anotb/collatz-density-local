module
public import DuskSound

/-! Recover the original label order without changing the duration histogram. -/
@[expose] public section
namespace CollatzLocal.Fold.Header.Dusk
open Finset CollatzPosDens.Level.FixedTime

variable {D r k h z H : ℕ}

private theorem rotate_sum {n : ℕ} (hn : 0 < n) (q : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range n, f ((q+i)%n)) = ∑ i ∈ range n, f i := by
  refine sum_bij (fun i _ => (q+i)%n) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hn))
    ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj hij
    have he : i ≡ j [MOD n] := Nat.ModEq.add_left_cancel' q hij
    exact he.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  · intro j hj
    let a := n - q%n + j
    refine ⟨a%n,mem_range.mpr (Nat.mod_lt _ hn),?_⟩
    have he : q + a%n ≡ q%n + a [MOD n] :=
      (Nat.mod_modEq q n).symm.add (Nat.mod_modEq _ _)
    have eq : q%n + a = n + j := by
      unfold a
      rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.mod_lt _ hn).le]
    rw [eq] at he
    exact (show (q + a%n)%n = (n+j)%n from he).trans (by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hj)])

/-- A complete table certifies durations in the order z + 3^k i, even
when the supplied z has nonzero upper ternary digits. -/
theorem Covered.certified (hr : 0 < r) (hc : Covered D r k h z 0 (3^h) H) :
    Certified D r k h z H := by
  obtain ⟨t,ht,hT⟩ := hc.realize hr
  let q := z / (3^k)
  refine ⟨fun i => t ((q+i)%3^h),?_,?_⟩
  · intro i _
    obtain ⟨u,ho,hl,hm⟩ := ht ((q+i)%3^h) (Nat.mod_lt _ (by positivity))
    rw [Nat.zero_add] at hm
    refine ⟨u,ho,hl,hm.trans ?_⟩
    have he : z + 3^k*i = z % (3^k) + 3^k*(q+i) := by
      unfold q
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
    rw [he, pow_add]
    exact ((Nat.mod_modEq (q+i) (3^h)).mul_left' _).add_left _
  · exact (rotate_sum (n:=3^h) (by positivity) q (fun i => 2^(112*(t i / 4)))).trans hT

#print axioms Covered.certified
end CollatzLocal.Fold.Header.Dusk
end
