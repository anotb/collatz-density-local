module

public import Level.Count.Delay.DelayedSumCode

/-!
# Joining adjacent checks

Each proof checks a consecutive range of extensions. Ending the kernel
calculation at an intermediate endpoint releases its cached arithmetic
before the following range is checked.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window.Audit
open Five

private theorem join_checks {f : ℕ → Bool} {x y : ℕ}
    (hx : Swap.checkRange f 0 x = true) (hy : Swap.checkRange f x y = true) :
    Swap.checkRange f 0 (x + y) = true := by
  induction y with
  | zero => exact hx
  | succ y ih =>
    rw [Swap.checkRange, Bool.and_eq_true] at hy
    rw [Nat.add_succ, Swap.checkRange, Bool.and_eq_true, Nat.zero_add]
    exact ⟨ih hy.1, hy.2⟩

theorem extend {e : Envelope} {q h l t a b cert : ℕ}
    (old : passes e q h l t a cert = true)
    (more : Swap.checkRange (test e q h l t cert) (a + 1) b = true) :
    passes e q h l t (a + b) cert = true := by
  simp only [passes, Bool.and_eq_true] at old ⊢
  refine ⟨old.1, ?_⟩
  rw [show a + b + 1 = a + 1 + b by omega]
  exact join_checks old.2 more

end CollatzLocal.Narrow.Delayed.Window.Audit
end
