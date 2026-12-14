module

public import Level.Count.Shift.SweepAlign
public import Level.Count.Forecast.BudgetBlock
public import Level.Count.Forecast.BudgetEnds

/-!
# Common-trajectory entropy law for the 13-letter inverse blocks

Maximize conditional entropy separately on each low slice. The displacement
bound for these same transports simultaneously aligns every future probe.
The preliminary comparisons then generate all the phases of a single path.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open Block (Coord translations)

variable {G : Finset ℕ}

private theorem tame_translation {n d i : ℕ} {v : Fin 1594323} {z : Coord n}
    (hi : i = 1 ∨ i = 2) (ht : z ∈ translations n d (i + 3 * v.val) 1) :
    Tame d v z := by
  classical
  obtain ⟨_, a, ⟨w, hw, ho, he⟩, ha⟩ := mem_filter.mp ht
  refine ⟨a, ha, ?_⟩
  have hn : (numerator w : ℤ) ≤ 1594323 * 2 ^ d := by
    have h := Nat.le_mul_of_pos_left (numerator w + 2 ^ w.length)
      (by positivity : 0 < 2 ^ ones w)
    have hb := (Nat.le_add_right _ _).trans (h.trans (numerator_bound w))
    rw [hw, ho] at hb
    change numerator w ≤ 1594323 * 2 ^ d at hb
    exact_mod_cast hb
  have hc : 3 * (1594323 * a - 2 ^ d * (v.val : ℤ)) =
      (2 : ℤ) ^ d * i - numerator w - 1594323 := by
    push_cast at he
    linear_combination he
  have hp : (1 : ℤ) ≤ 2 ^ d := one_le_pow₀ (by decide)
  have hn' : (0 : ℤ) ≤ numerator w := by positivity
  rw [abs_le]
  rcases hi with rfl | rfl <;> norm_num at hc ⊢ <;> omega

theorem active_blocks (h₅ : Header.Full 91 5 14) (h₆ : Header.Full 60 6 14)
    (G : Finset ℕ) : LocalBlocks G := by
  classical
  intro n e D m s t p hn hsize he hm hs hg hstate
  obtain ⟨i,hi,hmiss⟩ := hstate.miss
  obtain ⟨w,A,hw,hws,ha,has,hsplit,hpos,hent⟩ :=
    split_law (n := n) (by omega) hstate.nn hstate.sum
  let low (v : Fin 1594323) := i + 3 * v.val
  have hz (v) : ¬3 ∣ low v := by unfold low; omega
  have ht (v) : (translations n (m + 91) (low v) 1).Nonempty := by
    obtain ⟨z, h, _⟩ := Block.realized h₅ h₆ (hz v) 1 m n
    exact ⟨z, h⟩
  choose V M htr _ hopt using fun v =>
    exists_capacity (ht v) (rescale_nonneg (m + 91) (ha v))
  have hnext : State G n (e - (m + 91)) (mix w V) :=
    move hn he hi hmiss hw hws has hpos htr
  refine ⟨w,A,V,⟨hw,hws,ha,fun v => (htr v).output_nonneg,hsplit,hent,?_,?_⟩,hnext⟩
  · refine ⟨M, fun v => ⟨(htr v).nonneg, (htr v).row, (htr v).col, ?_⟩⟩
    intro x y h
    exact (htr v).support _ _ (fun hy => h (tame_translation hi hy))
  · intro L hL v
    have h := Block.gain h₅ h₆ hs hg hm (hz v) 1 hL (coord_size (n := n) (by omega))
      (rescale_nonneg (m + 91) (ha v)) ((sum_rescale n (m + 91) (A v)).trans (has v))
    rw [hopt v, ent_rescale] at h
    exact h

def admissible (G : Finset ℕ) : Access :=
  fun n e q a => ∃ p, State G n e p ∧ loss p = q ∧ noise p 155 = a

private theorem enter_branch (h₅ : Header.Full 91 5 14) (h₆ : Header.Full 60 6 14)
    (hl : ∀ {z : ℕ}, ¬3 ∣ z → ∀ y n : ℕ, LongLayout (translations n 278 z y) 1)
    (G : Finset ℕ) : Branch (admissible G) := by
  intro n e q a hn he h
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨u,v,hu,hv,hq,ha⟩ := preliminary h₅ h₆ hl hn he hp
  exact ⟨loss u, noise u 155, loss v, noise v 155,
    ⟨u,hu,rfl,rfl⟩, ⟨v,hv,rfl,rfl⟩, hq, ha⟩

theorem finish_steps {R C x : ℕ} (hb : LocalBlocks G) (hx : Deficit G 2400 R C x) :
    Finish (admissible G) R C x := by
  intro m e D s t q a hmax hD hs hm hscale hcost hg h
  obtain ⟨p,hp,rfl,rfl⟩ := h
  have hr : ActiveRule (checkpoint G (base p)) (increments (base p)) (D - 91 + 91) s t :=
    aligned_rule hb (base p) hs hg
  rw [Nat.sub_add_cancel (show 91 ≤ D by omega)] at hr
  refine phases_of_rule (S := checkpoint G (base p)) (E := increments (base p))
    (n := 2400 + R) hr hD (by omega) hmax hcost hm ?_ ?_ ?_ ?_
  · intro j hj
    have hbound : D ≤ D * (m + 1) := Nat.le_mul_of_pos_right D (by omega)
    have htime : 64 + j ≤ e := by omega
    obtain ⟨z,hz⟩ := pad (n := 2400 + R + 13 * (m + 1)) (by omega) htime hp
    exact ⟨_, 2 ^ (64 + j), hz, Nat.pow_le_pow_right (by decide) (by omega),
      shifted_loss p (64 + j) z, padded p j z⟩
  · intro c i k v hc hv
    obtain ⟨u,_,hu,_,rfl,_⟩ := hv
    exact terminal hu hc hx
  · intro j
    unfold increments base
    rw [sub_sub_sub_cancel_right, ← Nat.add_assoc 64]
    exact sub_nonneg.mpr (noise_mono hp.nn _)
  · unfold increments
    rw [telescope _ (by omega : 91 ≤ m * D + 182)]
    exact covered hp.nn hp.sum hscale

theorem sweepLaw_of_layouts (h₅ : Header.Full 91 5 14) (h₆ : Header.Full 60 6 14)
    (hl : ∀ {z : ℕ}, ¬3 ∣ z → ∀ y n : ℕ, LongLayout (translations n 278 z y) 1)
    (G : Finset ℕ) : SweepLaw G := by
  intro _ _ R C x b p T y _ hb hsize hx hy hbad
  have hinit := initial hy hbad
  rw [← Nat.add_assoc] at hinit
  obtain ⟨u, hu, hδ⟩ := hinit
  have hfirst : admissible G (2400 + R + 13 * b) (C + T)
      (scaledLoss (2400 + R + 13 * b) (bad G 2400 (R + 13 * b) (C + T) y))
      (noise u 155) := ⟨u, hu, hδ, rfl⟩
  refine trajectory (enter_branch h₅ h₆ hl G) (finish_steps (active_blocks h₅ h₆ G) hx)
    ?_ rfl hsize hb hfirst
  rintro n e q a ⟨v,hv,_,rfl⟩
  exact first_bill hv.nn hv.sum

end CollatzLocal.Narrow.Sweep
end
