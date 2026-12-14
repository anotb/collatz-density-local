module

public import Level.Count.Power.PowerGuardFace
public import Level.Count.Power.PowerGuardPrice
public import Level.Count.Power.PowerGuardBank
public import Level.Count.Power.PowerGuardPacket

/-!
# Conductors remaining after the small odd trajectories

An interval's upper endpoint and the lower bound on the odd part
give a common lower bound on the conductor. Five dyadic digits suffice
for the short range. Distinct lifts may stop at different lengths.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard
open CollatzPosDens PowerLocal

def Guard (A D s : ℕ) (a : ℤ) : Prop := (A : ℤ) ≤ a ∨ D ≤ s

def Clear (A D u l d k : ℕ) : Prop :=
  0 < d ∧ 22 ≤ k ∧ k ≤ D ∧ (k = 22 ∨ 3 ^ (k-1) * (l+1) < d * (2^u * A))

instance (A D u l d k : ℕ) : Decidable (Clear A D u l d k) := by unfold Clear; infer_instance

variable {A D u h b l d k s n i m p r : ℕ} {a : ℤ} {B : ℝ} {T : Bank}

theorem Clear.lower (c : Clear A D u l d k) (hs : 22 ≤ s) (g : Guard A D s a)
    (ha : |(d : ℝ) * ((2 : ℝ) ^ u * a / 3 ^ s) - l| ≤ 1) : k ≤ s := by
  rcases g with he | he
  · rcases c.2.2.2 with rfl | hq
    · exact hs
    by_contra! hk
    have ht : 3 ^ s * (l+1) < d * (2^u * A) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (by decide : 0 < 3) (by omega : s ≤ k-1))) hq
    have ht' : (3 : ℝ) ^ s * (l+1) < d * (2^u * (A : ℝ)) := by exact_mod_cast ht
    have he' : (A : ℝ) ≤ a := by exact_mod_cast he
    have hb : (d : ℝ) * ((2 : ℝ) ^ u * a / 3 ^ s) ≤ l+1 := by
      rw [abs_le] at ha
      linarith only [ha.2]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (_ + 1 : ℝ)] at hb
    exact (not_lt_of_ge hb) (ht'.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he' (by positivity)) (by positivity)))
  exact c.2.2.1.trans he

theorem Bank.face (e : T.Ready) (c : Clear A D u T.l T.d k) (hn : n ≤ u+h)
    (hb : T.bill u b n (weights k) (weights k) < P*K) : Face (Guard A D) u h b T.l T.d := by
  intro s a B z g hm ha
  have hs := c.lower z.low g ha
  have hw (t j : ℕ) : ‖future 1 (-(2 ^ u * (a : ResidueGroup s))) t j‖ ≤
      (weights k j : ℝ) / K * C s * B :=
    (z.future t j).trans (mul_le_mul_of_nonneg_right (weight_bound c.2.1 hs z.high)
      z.budget.pos.le)
  rw [e.bill_eq] at hb
  exact Packet.sound (F := ⟨u,b,T.l,T.d⟩) c.1 hn hm ha z.budget.pos
    (fun t _ j _ => hw _ _) (fun j _ => hw _ _) hb

def Flag (m i : ℕ) : Prop := (m >>> i) % 2 = 1

instance (m i : ℕ) : Decidable (Flag m i) := by unfold Flag; infer_instance

def Mask (Q : ℕ → ℤ → Prop) (u l d m : ℕ) : Prop :=
  ∀ i < 16, Flag m i → Face Q u 5 (2*i+1) l d

variable {Q : ℕ → ℤ → Prop}

theorem Mask.halves (hl : 0 < l) (h₁ : Mask Q u (2*l-1) (2*d) m)
    (h₂ : Mask Q u (2*l+1) (2*d) m) : Mask Q u l d m := by
  exact fun i hi hm => Face.halves hl (h₁ i hi hm) (h₂ i hi hm)

def unionTest (m p r : ℕ) : Bool :=
  Five.Swap.checkRange (fun i => decide (¬ Flag m i ∨ Flag p i ∨ Flag r i)) 0 16

theorem Mask.merge (h₁ : Mask Q u l d p) (h₂ : Mask Q u l d r)
    (hh : unionTest m p r = true) : Mask Q u l d m := by
  intro i hi hm
  have he : ¬ Flag m i ∨ Flag p i ∨ Flag r i :=
    of_decide_eq_true (Five.Swap.checkRange_sound hh (Nat.zero_le i) hi)
  exact (he.resolve_left (not_not.mpr hm)).elim (h₁ i hi) (h₂ i hi)

theorem Mask.all (h : Mask Q u l d 65535) : Face Q u 1 1 l d := by
  refine Face.common (by decide : 1 ≤ 5) fun i hi => h i hi ?_
  exact (show ∀ i < 16, Flag 65535 i by decide +kernel) i hi

def cut (code i : ℕ) : ℕ := (code >>> (7 * i)) % 128

def Bank.accept (T : Bank) (u k m code : ℕ) : Bool :=
  Five.Swap.checkRange (fun i => decide (¬ Flag m i ∨
    (cut code i ≤ u+5 ∧ T.bill u (2*i+1) (cut code i) (weights k) (weights k) < P*K))) 0 16

theorem Bank.cover (e : T.Ready) (k code : ℕ) (c : Clear A D u T.l T.d k)
    (h : T.accept u k m code = true) : Mask (Guard A D) u T.l T.d m := by
  intro i hi hm
  have he : ¬ Flag m i ∨
      (cut code i ≤ u+5 ∧ T.bill u (2*i+1) (cut code i) (weights k) (weights k) < P*K) :=
    of_decide_eq_true (Five.Swap.checkRange_sound h (Nat.zero_le i) hi)
  obtain ⟨hn,hb⟩ := he.resolve_left (not_not.mpr hm)
  exact Bank.face e c hn hb

end CollatzLocal.Narrow.PowerGuard
end
