module
public import FanGaleRow
public import FanGaleStake
import all FanBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At fixed rank, observed trits and lap, the row bound charges only the
sources of the given prefix. Their capital is constant on that prefix. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
set_option maxHeartbeats 1600000

private theorem uniform {S : Finset Item} {f : Item → ℝ} {n : ℕ} {D : ℝ}
    (index : Item → ℕ) (hn : 0 < n) (hi : ∀ a ∈ S, index a < n)
    (row : ∀ i (T : Finset Item), T ⊆ S → (∀ a ∈ T, index a = i) →
      (∑ a ∈ T, f a) ≤ D / n) : (∑ a ∈ S, f a) ≤ D := by
  have hmap : ∀ a ∈ S, index a ∈ range n := fun a h => mem_range.mpr (hi a h)
  calc
    _ = ∑ i ∈ range n, ∑ a ∈ S with index a = i, f a :=
      (sum_fiberwise_of_maps_to hmap f).symm
    _ ≤ ∑ _i ∈ range n, D / (n:ℝ) :=
      sum_le_sum fun i _ => row i _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    _ = D := by
      rw [sum_const,nsmul_eq_mul,card_range,mul_comm,div_mul_cancel₀ _ (by positivity)]

private theorem prefix_sum {A : Finset ℕ} {S : Finset Item} {b J R l k z c : ℕ}
    (hr : ∀ x ∈ A, code l (b+J) x < 2^(b+J))
    (hx : ∀ x ∈ A, x%3 ≠ 0) (hj : 2^J ≤ 3^R) (hl : R ≤ l)
    (hs : ∀ a ∈ S, a.1 ∈ A ∧ sound J a ∧
      view R a = (k,z) ∧ lap (code l (b+J)) b R a = c)
    (u : ℕ → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hc : ∀ x y, code l (b+J) x%2^b = code l (b+J) y%2^b → u x = u y) :
    (∑ a ∈ S, Read.amount A (code l (b+J)) b J a * u a.1) ≤ ∑ x ∈ A, u x := by
  let r := code l (b+J)
  let pref := fun x => r x % 2^b
  let P := A.image pref
  have ha : ∀ x ∈ A, pref x ∈ P := fun _ h => mem_image_of_mem _ h
  have hm : ∀ a ∈ S, pref a.1 ∈ P := fun a h => ha _ (hs a h).1
  refine (sum_fiberwise_of_maps_to hm _).symm.le.trans ?_
  refine le_trans ?_ (sum_fiberwise_of_maps_to ha u).le
  refine sum_le_sum ?_
  intro p hp
  obtain ⟨x,_,hxp⟩ := mem_image.mp hp
  let T := S.filter (fun a => pref a.1 = p)
  let B := A.filter (fun y => pref y = p)
  have bound : (∑ a ∈ T, Read.amount A r b J a) ≤ (B.card:ℝ) := by
    refine row_bound (k:=k) (z:=z) (p:=p) (c:=c) hr hx hj hl ?_
    intro a h
    obtain ⟨h',he⟩ := mem_filter.mp h
    obtain ⟨ha',hw,hv,ht⟩ := hs a h'
    exact ⟨ha',hw,hv,he,ht⟩
  calc
    _ = (∑ a ∈ T, Read.amount A r b J a) * u x := by
      rw [sum_mul]
      exact sum_congr rfl fun a h => congrArg (_ * ·) (hc a.1 x ((mem_filter.mp h).2.trans hxp.symm))
    _ ≤ (B.card:ℝ) * u x := mul_le_mul_of_nonneg_right bound (hu x)
    _ = ∑ y ∈ B, u y := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun y h => hc x y (hxp.trans (mem_filter.mp h).2.symm)

private theorem rank_cap (w : List Bool) : rank w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons e w ih =>
    have : bit e ≤ 1 := by cases e <;> decide
    rw [rank,List.length_cons]
    omega

theorem market {A : Finset ℕ} {lo hi b J R l : ℕ} (hA : A.Nonempty)
    (hr : ∀ x ∈ A, code l (b+J) x < 2^(b+J))
    (hx : ∀ x ∈ A, x%3 ≠ 0) (hj : 2^J ≤ 3^R) (hl : R ≤ l) (hh : hi ≤ b)
    (L : ℝ) (M : ℕ → View → ℝ) :
    (∑ a ∈ live l J A maskLaw, ticket A (code l (b+J)) b J R a *
      Real.exp (earned A (code l (b+J)) lo hi L M a.1 (view R a))) ≤ 1 := by
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  refine uniform (fun a => rank a.2) (Nat.succ_pos J) ?_ ?_
  · intro a ha
    exact Nat.lt_succ_of_le ((rank_cap _).trans_eq (live_good maskFair ha).2.2)
  intro k T hT hk
  rw [Nat.cast_succ]
  refine uniform (fun a => (view R a).2)
    (show 0 < 3^level R k from Nat.pow_pos (by decide)) ?_ ?_
  · intro a ha
    simp only [view,hk a ha]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  intro z U hU hz
  rw [Nat.cast_pow,Nat.cast_ofNat]
  let r := code l (b+J)
  refine Fan.group (lap r b R) Roll.turnPrior_valid.bound (by positivity) ?_
  intro c V hV ht
  have hview (a : Item) (ha : a ∈ V) : view R a = (k,z) :=
    Prod.ext (hk a (hU (hV ha))) (hz a (hV ha))
  let u (x : ℕ) := Real.exp (earned A r lo hi L M x (k,z))
  have bound : (∑ a ∈ V, Read.amount A r b J a * u a.1) ≤ A.card := by
    refine le_trans (prefix_sum (k:=k) (z:=z) (c:=c) hr hx hj hl ?_ u
      (fun _ => (Real.exp_pos _).le) ?_) (earned_bound L M A r lo hi (k,z))
    · intro a ha
      obtain ⟨ha',hw⟩ := live_good maskFair (hT (hU (hV ha)))
      exact ⟨ha',hw,hview a ha,ht a ha⟩
    · intro x y he
      exact congrArg Real.exp (earned_const L M A r (k,z) hh he)
  let D := 1 / ((J:ℝ)+1) / (3:ℝ)^level R k * Roll.turnPrior c
  calc
    _ = D * ((∑ a ∈ V, Read.amount A r b J a * u a.1) / A.card) := by
      rw [div_eq_mul_inv,sum_mul,mul_sum]
      refine sum_congr rfl fun a ha => ?_
      change ticket A r b J R a * Real.exp (earned A r lo hi L M a.1 (view R a)) = _
      rw [ticket,ht a ha,hview a ha,hk a (hU (hV ha))]
      unfold D u
      ring
    _ ≤ D := by
      have := Roll.turnPrior_valid.pos c
      exact mul_le_of_le_one_right (by unfold D; positivity) ((div_le_one hcard).mpr bound)

#print axioms market
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end

