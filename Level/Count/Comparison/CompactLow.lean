module

public import Level.Count.Comparison.CompactClose
public import Level.Count.Lift.LiftShape
public import Level.Count.Lift.LiftShort
public import Level.Count.Comparison.CompactResult
public import Level.Count.Comparison.CompactJoint

/-!
# Closing a group in the lower binary window

An ordinary group reaches the end of the window.  A group with higher
capacity stops earlier to leave room for its header.  In each case the
shift of that header exactly compensates the shorter prefix in the bound
on the numerator.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay
open CollatzPosDens.Level.FixedTime Gauss

def Closing (p : Profile) (cap t : ℕ) : Prop :=
  (cap = ordinary p ∧ t = lowWidth p) ∨
  (p.wide = 0 ∧ cap = 10 ∧ t + 520 = lowWidth p) ∨
  (p.wide = 1 ∧ cap = 17 ∧ t + 710 = lowWidth p) ∨
  (p.wide = 1 ∧ cap = 18 ∧ t + 1325 = lowWidth p)

variable {p : Profile} {x y e cap t b d n z : ℕ}

theorem Closing.ordinary (p : Profile) : Closing p (Gauss.ordinary p) (lowWidth p) :=
  .inl ⟨rfl, rfl⟩

theorem Closing.ofFits {a : Layout} {j : ℕ} (ha : Gauss.Fits p j a) (hne : a.cap ≠ 0) :
    Closing p a.cap (a.x a.groups) := by
  rcases ha.cap.resolve_left hne with ⟨hw, hc⟩ | ⟨hw, hc | hc⟩
  · exact .inr (.inl ⟨hw, hc, by simpa [Layout.suffix, hc] using ha.finish⟩)
  · exact .inr (.inr (.inl ⟨hw, hc, by simpa [Layout.suffix, hc] using ha.finish⟩))
  · exact .inr (.inr (.inr ⟨hw, hc, by simpa [Layout.suffix, hc] using ha.finish⟩))

private theorem close_one (hr : Regular p) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289) (hc : Closing p cap t)
    {L k : ℕ} (hl : p.width + e ≤ L + b) {w : BWord} (hw : w.length + b = t)
    (hk : ones w = k) (hf : k ≤ cap) :
    ∃ H, Slot p.steps x y (p.width + e) L H ∧
      H ≡ 2 ^ b * (3 ^ (p.steps - k) * Fold.numerator w) [MOD 2 ^ t] ∧
      H ≤ period p * lowAllowance p := by
  have hwidth : lowWidth p + highWidth p = p.width := Nat.sub_add_cancel hr.width.le
  rcases Nat.eq_zero_or_pos p.wide with hs | hs
  · rw [ite_eq_left hs] at he
    have hsteps : p.steps = 13 := by rw [Profile.steps, hs]
    have hallow : lowAllowance p = 186 := by simp [lowAllowance, hs]
    rw [period, hsteps, hallow]
    simp only [highWidth, ite_eq_left hs] at hwidth
    have cases13 : (cap = 8 ∧ t = lowWidth p) ∨ (cap = 10 ∧ t + 520 = lowWidth p) := by
      simpa [Closing, Gauss.ordinary, hs] using hc
    rcases cases13 with ⟨hcap, ht⟩ | ⟨hcap, ht⟩
    · have h := close13_low hx hw hk (by omega) (by omega) hl y
      rw [show t + 64 = p.width by omega] at h
      exact h
    · have h := close13_early hx hw hk (by omega) (by omega) hl y
      rw [show t + 584 = p.width by omega] at h
      exact h
  · have hs' : p.wide = 1 := Nat.le_antisymm hr.wide hs
    rw [ite_eq_right hs.ne'] at he
    have hsteps : p.steps = 26 := by rw [Profile.steps, hs']
    have hallow : lowAllowance p = 154000 := by simp [lowAllowance, hs']
    rw [period, hsteps, hallow]
    simp only [highWidth, ite_eq_right hs.ne'] at hwidth
    have cases26 : (cap = 14 ∧ t = lowWidth p) ∨ (cap = 17 ∧ t + 710 = lowWidth p) ∨
        (cap = 18 ∧ t + 1325 = lowWidth p) := by
      simpa [Closing, Gauss.ordinary, hs'] using hc
    rcases cases26 with ⟨hcap, ht⟩ | ⟨hcap, ht⟩ | ⟨hcap, ht⟩
    · have h := close26_low Compact.full241 hx hw hk (by omega) (by omega) hl y
      rw [Closed26, show t + 0 + 192 = p.width by omega] at h
      exact h
    · have h := close26_17 Compact.full241 Compact.full935 hx hw hk (by omega) (by omega) hl y
      rw [Closed26, show t + 710 + 192 = p.width by omega] at h
      exact h
    · have h := close26_18 Compact.full241 Compact.full1550 hx hw hk (by omega) (by omega) hl y
      rw [Closed26, show t + 1325 + 192 = p.width by omega] at h
      exact h

theorem close_low (hr : Regular p) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (hc : Closing p cap t) (hd : d + b = t) (slots : List ℕ) (hl : slots.length = n)
    (hbudget : ∀ j ∈ slots, p.width + e ≤ p.duration j + b)
    {f : Fin n → ℕ} (hf : ∀ i, f i ≤ cap) (hp : Block.Payload p.steps d f z) :
    ∃ H, Readings p.steps x y (p.width + e) p.duration slots H ∧
      H ≡ 2 ^ b * z [MOD 2 ^ t] ∧ H ≤ n * (period p * lowAllowance p) := by
  have h := hp.close (x := x) (y := y) (D := p.width + e) (b := b) (t := t)
    (cost := p.duration) (A := 0) (B := 0) (C := period p * lowAllowance p) hl
    (fun j hj i w hw hk => by
      obtain ⟨H, hH, hm, hu⟩ := close_one (y := y) hr hx he hc (hbudget j hj)
        (show w.length + b = t by rw [hw, hd]) hk (hf i)
      exact ⟨H, hH, hm, Nat.zero_le _, by simpa only [zero_add] using hu⟩)
  obtain ⟨H, hH, hm, _, hu⟩ := h
  exact ⟨H, hH, hm, by simpa only [mul_zero, zero_add] using hu⟩

end CollatzLocal.Narrow.LiftReplay
end
