module
public import WideCredit
public import PlusMerge

/-! Every packet grid with credit cap between one and thirteen supplies a full support. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide
open CollatzLocal.Batch Pack

theorem confirm_grid {m e n r k C : ℕ} {p : Prices m e} {f L : ℕ} {u s : ℕ → ℕ → ℕ}
    (hl : 1 ≤ C) (hu : C ≤ 13) (hn : 6 ≤ n) (hk : n ≤ 2^k) (hr : 6 ≤ r)
    (ht : 134217727 ≤ f * digit (clean n (u 1 5)) 0)
    (small : L < high) (floor : Cover (aboveFloor n L (s 0)) 0 r)
    (cov : ∀ c ≤ C, ∀ h < r,
      fast n r k p.a (if c = 0 then 0 else p.b) (if c = 0 then 0 else p.d)
        (u c) (u (min C (c+2))) (s c) (s (c-1)) h = true) :
    Support p f L 134217727 := by
  have hp : 0 < r := by omega
  have ht' : 134217727 ≤ f * value n (3*r) (u 1) 5 := by
    rw [value,Nat.mod_eq_of_lt (by omega : 5<3*r),Nat.div_eq_of_lt (by omega : 5<3*r),
      Nat.zero_mod]
    exact ht
  have pos : 0 < value n (3*r) (u 1) 5 := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at ht'
    omega
  have converted (c : ℕ) (hc : c ≤ C) (h : ℕ) (hh : h < r) :
      test n r k p.a (if c = 0 then 0 else p.b) (if c = 0 then 0 else p.d)
        (u c) (u (min C (c+2))) (s c) (s (c-1)) h = true := by
    rw [← fast_eq hn hk hh]
    exact cov c hc h hh
  have rows (c : ℕ) (hc : c ≤ C) (z : ℕ) :=
    lifted hn hk hp (by have := p.small; split <;> omega) (converted c hc) z
  have side (c z : ℕ) (hc : c ≤ C) : value n r (s c) z ≤ value n (3*r) (u c) z := by
    obtain ⟨h₀,h₁,h₂,_⟩ := rows c hc (z/3)
    rcases show z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 by omega with h | h | h
    · rwa [show 3*(z/3)+0 = z by omega] at h₀
    · rwa [show 3*(z/3)+1 = z by omega] at h₁
    · rwa [show 3*(z/3)+2 = z by omega] at h₂
  refine enlarge (w:=fun c => value n (3*r) (u c)) hl hu pos ht'
    (fun z => (floor_of_cover (by omega) hp small floor z).trans (side 0 z (Nat.zero_le _)))
    (fun c z _ => value_le (by omega) (3*r) (u c) z) ?_
  intro c z hc
  obtain ⟨_,_,_,h₀,h₁,h₂⟩ := rows c hc z
  refine ⟨h₀,h₁.trans (Nat.add_le_add_left ?_ _),h₂.trans (Nat.add_le_add_left ?_ _)⟩
  · split
    · rw [zero_mul]
    exact Nat.mul_le_mul_left _ (side _ _ hc)
  · split
    · rw [zero_mul]
    exact Nat.mul_le_mul_left _ (side (c-1) _ (by omega))


#print axioms confirm_grid
end CollatzLocal.Narrow.RangePlus.Wide
end
