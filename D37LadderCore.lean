module
public import D37PremiumCore

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Ladder
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000

open Lite (Witness D B K pid profile pack in_pack Valid Advance Law)
open Prior (scan upper)
open Premium (exp check local_step need coarseCheck)

/-- The last entry w k is a sentinel, so that the sum telescopes to 8192. -/
def payment (w : Nat → Nat) (z : Nat) : Nat → Nat
  | 0 => w 0 * 274877906944
  | i+1 => payment w z i + (w (i+1) - w i) * upper (exp z i)

def invoice (w : Nat → Nat) (k z : Nat) :=
  decide (D z = 256 * (D z / 256)) &&
  decide ((payment w z k)^256 * 2^(D z/256) ≤ 2^13056)

def fineCheck (w : Nat → Nat) (k : Nat) (s : Witness) (j : Nat) :=
  let z := s.fine j
  if pid z = 0 then invoice w k z && scan (need s z) 0 k
  else check s.profile s.fine 1560 j

def initial (p : Nat → Nat) (s : Witness) (t : Nat) :=
  let z := s.coarse t 0
  decide (K z = 0) && decide (B z = 0) && decide (p t ≤ 1000000) &&
    decide ((1000000-p t)^65536 * 2^(D z) ≤ 1000000^65536)

structure Ready (w p : Nat → Nat) (k : Nat) (s : Witness) (n : Nat) : Prop where
  terminal : w k = 8192
  first : scan (initial p s) 0 k = true
  small : ∀ t < k, pack (coarseCheck s t) 1 (s.top t) = true
  large : pack (fineCheck w k s) 0 (n+1) = true

section
variable {w p : Nat → Nat} {k : Nat}
variable {P : Nat → Nat → Nat → Prop} {i j n : Nat}
variable {s : Witness} {F : Nat → Nat → Nat → Prop}
  {C : Nat → Nat → Nat → Nat → Prop}

def Stair (w : Nat → Nat) (k : Nat) (C : Nat → Nat → Nat → Nat → Prop) (F : Nat → Nat → Nat → Prop) :=
  ∀ z : Nat, invoice w k z = true → (∀ j < k, C j (K z) (B z) (256*exp z j)) → Valid F z

theorem sheet_sound (hr : Ready w p k s n) (hs : s.profile = profile)
    (hi : i < k) (advance : Advance P)
    (laws : ∀ t : Nat, t < 512 → Law P 340 (profile t))
    (h₀ : Valid P (s.coarse i 0))
    (hj : j ≤ s.top i) : Valid P (s.coarse i j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hz : j = 0
    · exact hz.symm ▸ h₀
    have pass : coarseCheck s i j = true := in_pack (hr.small i hi) (by omega) (by omega)
    unfold coarseCheck at pass
    rw [hs] at pass
    exact local_step advance laws pass fun k hk => ih _ hk (by omega)

theorem fine_sound (hr : Ready w p k s n) (hs : s.profile = profile)
    (advance : Advance F) (ca : ∀ i < k, Advance (C i))
    (laws : ∀ t : Nat, t < 512 → Law F 1560 (profile t))
    (oldOk : ∀ i < k, ∀ j ≤ s.top i, Valid (C i) (s.coarse i j))
    (st : Stair w k C F) (hj : j ≤ n) : Valid F (s.fine j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have pass : fineCheck w k s j = true := in_pack hr.large (Nat.zero_le _) (by omega)
    simp only [fineCheck] at pass
    split at pass
    · rw [Bool.and_eq_true] at pass
      obtain ⟨hb,hv⟩ := pass
      refine st _ hb ?_
      intro i hi
      have hw : need s (s.fine j) i = true := Prior.scan_at hv (Nat.zero_le i) (by omega)
      simp only [need,Bool.and_eq_true,decide_eq_true_eq] at hw
      exact ca i hi (oldOk i hi _ hw.1.1.1) hw.1.1.2 hw.1.2 hw.2
    · rw [hs] at pass
      exact local_step advance laws pass fun k hk => ih _ hk (by omega)

end

section
variable {f : Nat → Bool} {a n m : Nat}

theorem scan_true (h : ∀ i, a ≤ i → i < a+n → f i = true) : scan f a n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih fun i h1 h2 => h i h1 (by omega)⟩

theorem packed (h : ∀ i, a ≤ i → i < a+n → f i = true) : pack f a n = true := by
  refine scan_true ?_
  intro j hj hj'
  apply scan_true
  intro i h1 h2
  exact h i (by omega) (by omega)

theorem pair {b : Nat} (e : a+n = b) (h : pack f a n = true) (g : pack f b m = true) :
    pack f a (n+m) = true := by
  refine packed fun i hi hi' => ?_
  by_cases he : i < b
  · exact in_pack h hi (by omega)
  exact in_pack g (by omega) (by omega)

end

#print axioms sheet_sound
#print axioms fine_sound
#print axioms packed
#print axioms pair
end CollatzLocal.Narrow.DensityRoute.Port.Ladder
end
