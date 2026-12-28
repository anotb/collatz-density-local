module
public import D37LiteBook

/-! Every priced row may use any checked predecessor of sufficient strength.
The interface isolates the physical profile laws. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Lite

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {P : Nat → Nat → Nat → Prop} {f : Nat → Nat} {p q i j n : Nat}

def Valid (P : Nat → Nat → Nat → Prop) (z : Nat) := P (K z) (B z) (D z)

/-- Longer columns and up to three extra prior columns per added rank. -/
def Advance (P : Nat → Nat → Nat → Prop) :=
  ∀ {u a z k b d}, P u a z → u ≤ k → a ≤ b + 3*(k-u) → d ≤ z → P k b d

/-- The reflected and ordinary profile inequalities are separate from
the integer evaluation of their mesh tests. -/
def Law (P : Nat → Nat → Nat → Prop) (q p : Nat) : Prop :=
  ∀ k b d x i h (v : Nat → Nat),
    old p = q+50+13*(k-rank p) →
    rank p ≤ k → x < 8192 → i < 8192 → h < 8192 →
    (∀ j < terms p, lag p j ≤ b ∧ P (k-rank p) (b-lag p j) (v j)) →
    (if terms p = 1 then reflected p x i h (v 0) d else price p x v d) = true →
    P k b d

theorem edge_at {z : Nat} (e : edges f p z j n = true) (hi : i < n) :
    idx z i < j ∧ allowed p z (f (idx z i)) i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [edges,Bool.and_eq_true,decide_eq_true_eq] at e
    by_cases a : i = n
    · rw [a]; exact e.1
    exact ih e.2 (by omega)

theorem bridgeEdge {z y : Nat} (advance : Advance P) (ha : allowed p z y i = true)
    (hy : Valid P y) :
    lag p i ≤ B z ∧ P (K z-rank p) (B z-lag p i) (D y) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ha
  exact ⟨ha.1.2,advance hy (by omega) (by omega) (Nat.le_refl _)⟩

theorem legal_profile {t : Nat} (ht : t < 512) : legal (profile t) = true :=
  in_pack (f:=fun i => legal (profile i)) (a:=0) (n:=512) legalAll (Nat.zero_le _) ht

theorem book (z : Nat) : 1 ≤ terms (profile (pid z)) := by
  have h := legal_profile (t:=pid z) (Nat.mod_lt _ (by decide))
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1

theorem local_step (advance : Advance P)
    (laws : ∀ t : Nat, t < 512 → Law P q (profile t))
    (pass : check profile f q j = true) (prev : ∀ i < j, Valid P (f i)) :
    Valid P (f j) := by
  let z := f j
  let p := profile (pid z)
  let v := fun i => D (f (idx z i))
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
  have he : edges f p z j (terms p) = true := pass.1.2
  have hlen : 0 < terms p := book z
  have ok0 := (edge_at he hlen).2
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok0
  refine laws (pid z) (Nat.mod_lt _ (by decide)) (K z) (B z) (D z)
    (mesh z) (mirror z) (refl z) v pass.1.1 ?_ ?_ ?_ ?_ ?_ pass.2
  · change rank p ≤ K z
    omega
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · intro i hi
    obtain ⟨hi',ha⟩ := edge_at he hi
    exact bridgeEdge advance ha (prev _ hi')


variable {s : Witness} {F : Nat → Nat → Nat → Prop}
  {C : Nat → Nat → Nat → Nat → Prop}

def Stair (C : Nat → Nat → Nat → Nat → Prop) (F : Nat → Nat → Nat → Prop) :=
  ∀ z : Nat, bill z = true → (∀ j < 3, C j (K z) (B z) (256*exp z j)) → Valid F z

theorem sheet_sound (hr : Ready s n) (hs : s.profile = profile)
    (hi : i < 3) (advance : Advance P)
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

theorem fine_sound (hr : Ready s n) (hs : s.profile = profile)
    (advance : Advance F) (ca : ∀ i < 3, Advance (C i))
    (laws : ∀ t : Nat, t < 512 → Law F 1560 (profile t))
    (oldOk : ∀ i < 3, ∀ j ≤ s.top i, Valid (C i) (s.coarse i j))
    (st : Stair C F) (hj : j ≤ n) : Valid F (s.fine j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have pass : fineCheck s j = true := in_pack hr.large (Nat.zero_le _) (by omega)
    simp only [fineCheck] at pass
    split at pass
    · rw [Bool.and_eq_true] at pass
      obtain ⟨hb,hv⟩ := pass
      refine st _ hb ?_
      intro i hi
      have hw : need s (s.fine j) i = true := Prior.scan_at hv (Nat.zero_le _) hi
      simp only [need,Bool.and_eq_true,decide_eq_true_eq] at hw
      exact ca i hi (oldOk i hi _ hw.1.1.1) hw.1.1.2 hw.1.2 hw.2
    · rw [hs] at pass
      exact local_step advance laws pass fun k hk => ih _ hk (by omega)

#print axioms legal_profile
#print axioms edge_at
#print axioms bridgeEdge
#print axioms book
#print axioms local_step
#print axioms sheet_sound
#print axioms fine_sound

end CollatzLocal.Narrow.DensityRoute.Port.Lite
end
