module
public import D37SummitBook
public import D37LadderCore

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Lite (K B D pid mesh rank old shift terms mult lag mass price reflected allowed
  Witness Valid Advance Law bridgeEdge pack in_pack)
open Premium (check idx edge_at edges mirror refl need coarseCheck)
open Ladder (Ready fineCheck Stair)
variable {P : Nat → Nat → Nat → Prop} {f : Nat → Nat} {p₀ q i j n : Nat}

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



section
variable {w p : Nat → Nat} {k : Nat}
variable {s : Witness} {F : Nat → Nat → Nat → Prop}
  {C : Nat → Nat → Nat → Nat → Prop}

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


#print axioms local_step
#print axioms sheet_sound
#print axioms fine_sound
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
