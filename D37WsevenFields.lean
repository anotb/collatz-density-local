module

public import D37WsevenGrid
public import D37VisitArrival

/-! Columns need a new estimate only at a strict improvement over both
the previous row at this width and the next greater width. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar.Thin
open Digits Variation Variation.Cascade

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def cell (z y : ℕ) : ℕ := (z >>> (59*(y-1))) % 2^59
def previous (z y : ℕ) : ℕ := if y ≤ 1 then 2^58 else cell z (y-1)
def jump (z parent y : ℕ) : Bool :=
  decide (cell z y < previous z y ∧ cell z y < cell parent y)

/-- A large penalty prevents charging a short-column jump above 900. -/
def size (d z parent : ℕ) : ℕ → ℕ
  | 0 => 0
  | y+1 => size d z parent y +
    if jump z parent (y+1) then (if y+1+d ≤ 900 then 1 else 100000) else 0

def Owed (d N z parent : ℕ) : Prop :=
  ∀ y, 1 ≤ y → y ≤ N → y+d ≤ 900 → jump z parent y = true →
    V (y+d) d * 2^58 ≤ (cell z y : ℝ)

variable {d h N H z p : ℕ}

theorem jump_low (hs : size d z p N < 100000) {y : ℕ} (hy : 1 ≤ y)
    (hN : y ≤ N) (hj : jump z p y = true) : y+d ≤ 900 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [size] at hs
    rcases Nat.eq_or_lt_of_le hN with rfl | hl
    · rw [ite_eq_left hj] at hs
      split at hs <;> omega
    exact ih (by omega) (by omega)

theorem scale_down (hh : d ≤ h) (hN : N ≤ H) (hp : PriceRow h H p) : PriceRow d N p := by
  intro y hy hi
  exact (mul_le_mul_of_nonneg_right (donor (le_refl y) hh) (by positivity)).trans
    (hp y hy (hi.trans hN))

theorem below (hh : d ≤ h) (hN : N ≤ H) (hp : PriceRow h H p)
    (hs : size d z p N < 100000) (hz : Owed d N z p) :
    PriceRow d N z := by
  intro y hy hi
  change V (y+d) d * 2^58 ≤ (cell z y : ℝ)
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases hp' : cell p (y+1) ≤ cell z (y+1)
    · exact (scale_down hh hN hp (y+1) hy hi).trans (Nat.cast_le.mpr hp')
    by_cases hb : previous z (y+1) ≤ cell z (y+1)
    · refine le_trans ?_ (Nat.cast_le.mpr hb)
      by_cases h1 : y+1 ≤ 1
      · rw [previous,ite_eq_left h1,Nat.cast_pow,Nat.cast_ofNat]
        exact mul_le_of_le_one_left (by positivity) (V_le_one _ _)
      rw [previous,ite_eq_right h1,Nat.add_sub_cancel]
      exact (mul_le_mul_of_nonneg_right (donor (Nat.le_succ y) (le_refl d))
        (by positivity)).trans (ih (by omega) (by omega))
    have hj : jump z p (y+1) = true :=
      decide_eq_true ⟨lt_of_not_ge hb,lt_of_not_ge hp'⟩
    exact hz (y+1) hy hi (jump_low hs hy hi hj) hj

def matchesRow (N z t : ℕ) : Prop :=
  ∀ i < N, cell z (i+1) = 1024 * lookup t (i+1)
instance (N z t : ℕ) : Decidable (matchesRow N z t) := by unfold matchesRow; infer_instance

theorem matched {t : ℕ} (hn : N < 1696)
    (h : ∀ {y e : ℕ}, y < 1696 → e ≤ d → V (y+e) e ≤ massBill (lookup t y))
    (hs : matchesRow N z t) : PriceRow d N z := by
  intro y hy hi
  change V (y+d) d * 2^58 ≤ (cell z y : ℝ)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  rw [hs i (by omega),Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right (h (hi.trans_lt hn) le_rfl) (by positivity)).trans_eq ?_
  unfold massBill
  ring

#print axioms jump_low
#print axioms scale_down
#print axioms below
#print axioms matched

end CollatzLocal.Narrow.DensityRoute.Port.Calendar.Thin
end

/- Carry the actual sums for each of the three tail differences. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar.Thin
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 25000

def Costs (D : ℕ) : Prop :=
  15922 ≤ D ∧ ∃ a b c C : ℝ, Tail D a b c ∧
    a+b+c ≤ 0.369 ∧ b+c ≤ 0.289 ∧ c ≤ 0.204 ∧
    Packed 7740 w41.date C ∧ seam C ≤ 0.161 ∧
    ∀ k : Fin 8, ∃ r, Height D k r ∧ r+a+b+c+0.774 ≤ (quote k : ℝ)/10000

variable {t D : ℕ}

theorem entry (hp : Costs D) (ht : 1 ≤ t) (h : Pass (t % 3^1560)) :
    ∃ (A : Finset BWord) (ξ : ℝ), Restart.SeedAt ξ A ∧ 0 ≤ ξ ∧ ξ ≤ 3/4 ∧
      ∀ β : BWord → ℝ, Restart.Weighted A β → (∀ u ∈ A, β u = 1) →
        Mixed.Entry (Restart.total A β t) (Restart.B A β t) := by
  obtain ⟨hd,a,b,c,C,hx,hsum,hs26,hs27,hs,hfee,hrows⟩ := hp
  obtain ⟨k,ξ,U,hU,hq⟩ := h
  rw [initial_mod] at hq
  obtain ⟨r,hr,hpay⟩ := hrows k
  obtain ⟨E,e,hE,htr,hL,hU'⟩ := hr.apply hx ht (by omega) hU hq
  refine ⟨gate E,ξ,gate_seed hE,hU.1,hU.2.1,fun β hβ ho => ?_⟩
  have hm := total_gate hE (D:=D) (by omega) t ho
  have hl := seam_charge hE hs ht hd
  obtain ⟨h₁,h₂,h₃⟩ := htr
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₁
  obtain ⟨b₁,b₂⟩ := abs_le.mp h₂
  obtain ⟨c₁,c₂⟩ := abs_le.mp h₃
  obtain ⟨h25,h26,h27,_⟩ := grid_facts
  have hv := mass_gate_le hE (j:=27) (by decide) le_rfl (D:=D) (by omega) 7740 t
  have hu : (quote k : ℝ) ≤ 110000 := by exact_mod_cast quote_upper k


  have g₁ := B_gate_le hE (j:=25) le_rfl (by decide) (D:=D) (by omega) t hβ
  have g₂ := B_gate_le hE (j:=26) (by decide) (by decide) (D:=D) (by omega) t hβ
  have g₃ := B_gate_le hE (j:=27) (by decide) le_rfl (D:=D) (by omega) t hβ
  rw [h25] at g₁
  rw [h26] at g₂
  rw [h27] at g₃
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hm,hl,hfee,hpay,hL,a₁,b₁,c₁]
  · linarith only [hm,hv,hU',hu,hpay,a₂,b₂,c₂]
  · linarith only [hm,hl,hfee,hsum,g₁,a₁,b₁,c₁]
  · linarith only [hm,hl,hfee,hs26,g₂,b₁,c₁]
  · linarith only [hm,hl,hfee,hs27,g₃,c₁]

#print axioms entry

end CollatzLocal.Narrow.DensityRoute.Port.Calendar.Thin
end
