module

public import Level.Count.Power.PowerGuardShort
public import Level.Count.Power.PowerPathLong
public import Level.Count.Power.PowerLocal

/-!
# All centered skips up to sixty

The local test covers the first twenty-three skips. Above those,
the small odd trajectories and the interval comparison have
complementary domains.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerLocal
open CollatzPosDens PowerGuard

theorem delta_lt {s u : ℕ} (hs : 22 ≤ s) (hu : u ≤ 22) : delta s u < 1 := by
  have h : limit u (key s) < 1000 :=
    (show ∀ u ≤ 22, ∀ i ≤ 13, 5 ≤ i → limit u i < 1000 by decide +kernel)
      u hu _ (by unfold key; omega) (by unfold key; omega)
  rw [delta,div_lt_one (by norm_num)]
  exact_mod_cast h

theorem first : Span 0 22 := by
  intro s hs ht u _ hu _ a hp ha hb hy B p
  have hx := ((isUnit_two_residueGroup s).pow u).mul hy
  refine p.strict (delta_lt hs hu) hx (discount (by omega) ht hu ha ?_)
  rwa [abs_of_pos hp]

theorem middle : Span 23 60 := by
  intro s hs ht u hl hu _ a hp ha hb hy B p
  by_cases g : Guard 128 52 s a
  · exact (shortFace hl hu).close ⟨hs,ht,hp,ha,hb,hy,p⟩ g
  have hz : a < 128 := lt_of_not_ge fun hh => g (Or.inl hh)
  have hd : s ≤ 52 := le_of_not_gt fun hh => g (Or.inr hh.le)
  have h := PowerPath.long_strict hs ht (by omega : u ≤ 300) (by omega) hp ha hz hb hy
  exact h.trans_le (le_mul_of_one_le_right (C_pos s).le p.1)

theorem lower : Span 0 60 := first.join middle

theorem Span.finish (h : Span 61 300) : MixedProfile := (lower.join h).mixed

end CollatzLocal.Narrow.PowerLocal
end
