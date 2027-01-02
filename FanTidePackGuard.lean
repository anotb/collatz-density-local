module
public import FanTidePackCut
public import FanTidePackPeaks

/-! An independently replayed step fixes the new legal values and
bounds the current moment at every unit, including the forced moves. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
open Raw Batch
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1500000

def First (u : ℕ) (up : Bool) : Prop :=
  ∀ i : Fin 729, Raw.seed u up.toNat i ≤ Raw.price u up.toNat 0

instance (u : ℕ) (up : Bool) : Decidable (First u up) := by
  unfold First
  infer_instance

theorem first1m : First 1 false := by decide +kernel
theorem first1p : First 1 true := by decide +kernel
theorem first2m : First 2 false := by decide +kernel
theorem first3m : First 3 false := by decide +kernel
theorem first3p : First 3 true := by decide +kernel

structure Stage (d u : ℕ) (up : Bool) (t : ℕ) (a b c e : State) : Prop where
  hits0 : Hits d u up t a
  hits1 : Hits d u up (t-1) b
  hits2 : Hits d u up (t-2) c
  hits3 : Hits d u up (t-3) e
  bound : ∀ j≤t, ∀ x : ℕ, x%3≠0 → logical d (params u up) j x ≤ Raw.price u up.toNat j

variable {d u t : ℕ} {up : Bool} {a b c e v : State}

theorem initial (ok : Correct u up) (hf : First u up) :
    Stage d u up 0 nil nil nil nil := by
  refine ⟨fun h => by omega,fun h => by omega,fun h => by omega,fun h => by omega,?_⟩
  intro j hj x _
  obtain rfl : j = 0 := by omega
  have h : Raw.seed u up.toNat (x%729) ≤ Raw.price u up.toNat 0 :=
    hf ⟨_,Nat.mod_lt _ (by decide)⟩
  rw [seed_raw ok,Nat.mod_mod] at h
  exact h

theorem stage_step (hd : Supported d) (ok : Correct u up) (ht : t+1≤71)
    (h : Stage d u up t a b c e)
    (hg : Good d u up.toNat t a b c e v (Raw.price u up.toNat (t+1))) :
    Stage d u up (t+1) v a b c := by
  have hv := current hd (by omega) ok h.hits0 h.hits1 h.hits2 h.hits3
  have at_row (r : ℕ) (hr : r<rows d) (hx : r%3≠0) :
      ((! Raw.legal r) || memo v (addr r) == frame d u up (t+1) r) = true ∧
      test (Raw.price u up.toNat (t+1)) (frame d u up (t+1) r) = true := by
    have hr' := hg r (Nat.zero_le _) hr
    rw [Raw.check,ite_eq_right hx] at hr'
    dsimp only at hr'
    rw [mix_at hd (by omega) hv hx,Bool.and_eq_true] at hr'
    exact hr'
  refine ⟨?_,h.hits0,h.hits1,h.hits2,?_⟩
  · intro _ r hr hl
    have hx : r%3≠0 := by simp [Raw.legal] at hl; omega
    simpa only [hl,Bool.not_true,Bool.false_or,memo_eq,beq_iff_eq] using (at_row r hr hx).1
  · intro j hj x hx
    rcases Nat.lt_or_eq_of_le hj with hj|rfl
    · exact h.bound j (by omega) x hx
    · have hp : Raw.price u up.toNat (t+1)<high :=
        (Nat.mod_lt _ (by decide : 0<4294967296)).trans (by decide)
      exact cover hd _ ht hp (fun r hr hs => (at_row r hr hs).2) x hx

theorem paid (hd : Supported d) (ok : Correct u up) (hf : First u up)
    (hc : Raw.Chain d u up.toNat t a b c e) (ht : t≤71) :
    Stage d u up t a b c e := by
  induction hc with
  | init => exact initial ok hf
  | next _ h ih => exact stage_step hd ok ht (ih (by omega)) h

theorem price_bound (hd : Supported d) (ok : Correct u up) (hf : First u up)
    (hp : Raw.Proof d u up.toNat) (j : ℕ) (hj : j≤71) (x : ℕ) (hx : x%3≠0) :
    logical d (params u up) j x ≤ Raw.price u up.toNat j := by
  obtain ⟨_,_,_,_,h⟩ := hp
  exact (paid hd ok hf h le_rfl).bound j hj x hx

theorem bounds1 (hm : Raw.Proof 16 1 0) (hp : Raw.Proof 16 1 1)
    (up : Bool) (t : ℕ) (ht : t≤71) (x : ℕ) (hx : x%3≠0) :
    logical 16 (params 1 up) t x ≤ peak1 up t := by
  cases up
  · exact price_bound (.inr rfl) correct1m first1m hm t ht x hx
  · exact price_bound (.inr rfl) correct1p first1p hp t ht x hx

theorem bounds2 (hm : Raw.Proof 13 2 0)
    (t : ℕ) (ht : t≤71) (x : ℕ) (hx : x%3≠0) :
    logical 13 (params 2 false) t x ≤ peak2 t :=
  price_bound (.inl rfl) correct2m first2m hm t ht x hx

theorem bounds3 (hm : Raw.Proof 13 3 0) (hp : Raw.Proof 13 3 1)
    (up : Bool) (t : ℕ) (ht : t≤71) (x : ℕ) (hx : x%3≠0) :
    logical 13 (params 3 up) t x ≤ peak3 up t := by
  cases up
  · exact price_bound (.inl rfl) correct3m first3m hm t ht x hx
  · exact price_bound (.inl rfl) correct3p first3p hp t ht x hx

#print axioms price_bound
#print axioms bounds1
#print axioms bounds2
#print axioms bounds3
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
end
