module

public import Level.Count.Tree.Height
public import Level.Count.Tree.Union
public import Level.Count.Lift.LiftReceiver

/-!
# Varying the arithmetic price

The denominator charges the height bound, pays for the visit, then
subtracts the logarithm of the number of incomparable leaves. All
powers in this comparison can remain symbolic.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset Five FourRoute CollatzPosDens.Level.FixedTime

variable {N t x C L P : ℕ} {F A : Finset ℕ}

private theorem four_times (j : ℕ) : 4 * 2 ^ j = 2 ^ (2 + j) := by
  rw [pow_add]
  rfl

private theorem factor_times (j k : ℕ) : 4 ^ j * 2 ^ k = 2 ^ (2 * j + k) := by
  rw [pow_add, pow_mul]
  rfl

theorem height_above (hc : 410000 ≤ C) (hx : 3 ^ 11315 ≤ 4 * x)
    (p : Trace x t 8915 C) : 2 ^ 410064 ≤ t := by
  have hx0 : 2 ^ 17900 ≤ x := by
    have h : (2 : ℕ) ^ 17902 ≤ 3 ^ 11315 := by decide +kernel
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    calc
      _ = 2 ^ (2 + 17900) := four_times 17900
      _ ≤ _ := h.trans hx
  have h : 2 ^ (2 * 8915 + 410064) ≤ 2 ^ (C + 17900) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4 ^ 8915)
  calc
    _ = 2 ^ (2 * 8915 + 410064) := factor_times 8915 410064
    _ ≤ 2 ^ (C + 17900) := h
    _ = 2 ^ C * 2 ^ 17900 := pow_add _ _ _
    _ ≤ 2 ^ C * x := Nat.mul_le_mul_left _ hx0
    _ ≤ _ := p.bounds.1

theorem height_below (hx : x < 3 ^ 11315)
    (h : 3 ^ 8915 * t ≤ 2 ^ C * x) : t ≤ 2 ^ (C + 3804) := by
  have h3 : 3 ^ 2400 ≤ 2 ^ 3804 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3 ^ 8915)
  calc
    _ ≤ 2 ^ C * x := h
    _ ≤ 2 ^ C * 3 ^ 11315 := Nat.mul_le_mul_left _ hx.le
    _ = 3 ^ 8915 * (2 ^ C * 3 ^ 2400) := by rw [mul_left_comm, ← pow_add]
    _ ≤ 3 ^ 8915 * (2 ^ C * 2 ^ 3804) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = _ := by rw [← pow_add]

theorem at_level (ht : 0 < t) (h : 2 ^ 399922 * t ≤ N) :
    399920 ≤ clockLevel N t := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hh : (2 : ℝ) ^ (399922 : ℕ) * t ≤ N := by exact_mod_cast h
  rw [show 399922 = (399920 : ℕ) + 2 by decide, pow_add] at hh
  have hb : (2 : ℝ) ^ (399920 : ℕ) ≤ N / (9 / 4 : ℝ) / t := by
    rw [le_div_iff₀ ht0, le_div_iff₀ (by norm_num)]
    have hpos : 0 ≤ (2 : ℝ) ^ (399920 : ℕ) * t := by positivity
    linarith only [hh,hpos]
  have hh' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hb
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hh'
  push_cast at hh'
  exact hh'

/-- Successful classes supply a terminal family at every later binary scale. -/
def Offers (y : ℕ) : Prop :=
  ∀ N t : ℕ, 1024 ≤ t → t % 3 ^ 2400 = y → 399920 ≤ clockLevel N t → VisitPack N t

/-- Height, time and seed conditions on each selected leaf. -/
def Leaf (x : ℕ) : Prop :=
  x < 3 ^ 11315 ∧ 3 ^ 11315 ≤ 4 * x ∧ ¬ 3 ∣ x ∧
    ∃ j ≤ 627690, ∃ E, Trace 5 x j E

theorem receiver_of_route (hc : 410000 ≤ C) (hx : Leaf x)
    (hr : Routed F 2400 8915 C x) :
    ∃ t, t % 3 ^ 2400 ∈ F ∧ tmap^[C] t = x ∧ Timed t ∧ t ≤ 2 ^ (C + 3804) := by
  obtain ⟨hxl,hxu,_,j,hj,E,p⟩ := hx
  obtain ⟨t,ht,hf,htx,tr,high⟩ := hr.receiver p.pos
  refine ⟨t,hf,htx,?_,height_below hxl high⟩
  exact from_five_timed (p.trans tr) (height_above hc hxu tr) (by omega)

theorem count_large (hp : C + 3804 + 266 ≤ P + L) (hc : 410000 ≤ C)
    (ha : Separated A) (hm : 2 ^ L ≤ A.card)
    (hs : ∀ x ∈ A, Leaf x ∧ Routed F 2400 8915 C x) (hf : ∀ y ∈ F, Offers y)
    (hn : 2 ^ (399922 + (C + 3804)) ≤ N) :
    N ≤ 2 ^ P * (clockBand N).card := by
  refine union_count ha hm ?_
  intro x hx
  obtain ⟨l,r⟩ := hs x hx
  obtain ⟨t,hf',htx,ht,hu⟩ := receiver_of_route hc l r
  have hgap := scale_gap (u := 399922) hu hn rfl
  have hV := hf _ hf' N t ht.large rfl (at_level (lt_of_lt_of_le (by decide) ht.large) hgap)
  have ht' : 3 * t ≤ N := (Nat.mul_le_mul_right t
    ((by decide : 3 ≤ 2 ^ 2).trans
      (Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 399922)))).trans hgap
  obtain ⟨U,hc',hsub,hits⟩ := hV.count ht ht'
  refine ⟨U,hc'.trans (Nat.mul_le_mul_right _ ?_),hsub,fun n h => ?_⟩
  · refine (scale_price hu (u := 266) rfl).trans ?_
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.add_comm 266 (C + 3804)).le.trans hp)
  · obtain ⟨j,hj⟩ := hits n h
    exact ⟨C + j, by rw [Function.iterate_add_apply, hj, htx]⟩

theorem count_floor (hp : C + 3804 + 266 ≤ P + L) (hc : 410000 ≤ C)
    (hb : 399922 + (C + 3804) + 20 ≤ 2 * P)
    (ha : Separated A) (hm : 2 ^ L ≤ A.card)
    (hs : ∀ x ∈ A, Leaf x ∧ Routed F 2400 8915 C x) (hf : ∀ y ∈ F, Offers y)
    (N : ℕ) : ⌊(1 / 2 ^ P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply Gate.floor_general (by omega)
  intro hN
  rcases le_total (2 ^ (399922 + (C + 3804))) N with hn | hn
  · exact count_large hp hc ha hm hs hf hn
  exact Gate.interpolate (Sprout.square N hN) hn hb

end CollatzLocal.Narrow
end
