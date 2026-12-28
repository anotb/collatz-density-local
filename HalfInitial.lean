module

public import HalfFlow
import all Level.Five.GateNarrowForecastClockLaw
import all Level.Five.GateNarrowForecastApply

/-!
# A fixed finite mark

The 129th forecast looks ahead from 404308 to 465529 odd steps.
In the interval [−1960,100000] at that date every later convolution
of the terminal test pays at least .499 by the median and an upper tail.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Half

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192
attribute [local irreducible] upperFine restrictNative fine family

variable {A : Finset BWord} {α β : BWord → ℝ} {j t K : ℕ}

theorem state (ha : Seed A) (hs : HighFine A α t)
    (hw : Weighted A β) (hm : Decreasing A β)
    (he : ∀ u ∈ A, β u = α u) : State A β t :=
  ⟨forecast_laws initiation ha hw hm hs.1, entry_of_weights ha hw hm he hs.1 hs.2.1 hs.2.2⟩

theorem dates : d 129 = 404308 ∧ d (129+3) = 465529 ∧ curQ 129 = 61221 := by decide +kernel

noncomputable def initial (S : ℕ) : ℝ :=
  if 2 * 465529 ≤ S + 1960 ∧ S ≤ 2 * 465529 + 100000 then 1 else 0

theorem initial_test : ForecastTest initial := by
  intro S
  unfold initial
  split <;> norm_num

private theorem tail (n : ℕ) (hn : n ≤ 400000000) :
    1 - waitAvg n (finishBy (2*n + 130000)) 0 ≤ 0.001 := by
  have h := waitAvg_too_late (n := n) (L := 2*n+130000) (x := 65000)
    (by omega) (by norm_num) (by push_cast; linarith)
  refine h.trans ((exp_le_pow 10 ?_).trans (by norm_num))
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [show (n : ℝ) ≤ 400000000 by exact_mod_cast hn]

private theorem included {k n i S : ℕ} (he : k + n = K)
    (ht : 2 * k ≤ S + 1960 ∧ S ≤ 2 * k + 100000)
    (hi : 2*n-1 < i) (hu : i ≤ 2*n + 130000) :
    Book.finalMark K (S+i) = 1 := by
  have he' : 2 * (K+34210) = 2*k + 2*n + 68420 := by rw [← he]; ring
  rw [Book.finalMark,clockWindow,he',ite_eq_left (by omega)]

theorem gain (hl : 465529 ≤ K) (hu : K ≤ 400000000) (S : ℕ) :
    0.499 * initial S ≤ waitAvg (K-465529) (Book.finalMark K) S := by
  rw [initial]
  split
  · rename_i ht
    have hl' := hl
    rcases hl.eq_or_lt with rfl | hk
    · rw [Nat.sub_self,waitAvg_zero,Book.finalMark,clockWindow,ite_eq_left (by omega)]
      norm_num
    let n := K-465529
    have hn : 0 < n := by unfold n; omega
    have he : 465529 + n = K := Nat.add_sub_of_le hl'
    have hm := seed_half (h := n) (S := 2*n-1) (by omega)
    rw [← waitAvg_complement] at hm
    have hi := waitAvg_interval (t := S) (L := 2*n-1) (R := 2*n+130000)
      (Book.final_test K) n (fun _ hi hu => included he ht hi hu)
    have hr := tail n (by unfold n;omega)
    change 0.499 * 1 ≤ waitAvg n (Book.finalMark K) S
    linarith only [hm,hi,hr]
  rw [mul_zero]
  exact ((Book.final_test K).avg _ _).1

theorem State.net (h : State A β t) (hl : 129 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.499 * Active.clock A β t 129 initial ≤
      booked A β t j + Book.pending A β t j K + 0.144 * total A β t 144 := by
  have ht := h.transport (by decide : 125 ≤ 129) hl hu hk hK
  have hbase : 465529 ≤ K := dates.2.1.symm.trans_le
    ((d_le (by omega : 129+3 ≤ j+3) (by omega)).trans hk)
  have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
    (Mid.final_date.trans_le (by decide)))
  have hg := clock_scaled h.laws.weighted (by decide : 129 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by decide)) (by norm_num : (0.499 : ℝ) ≤ 1)
    initial_test ((Book.final_test K).avg _) (gain hbase hmax)
  have hc : Ledger.charge 253 - Ledger.charge 129 ≤ 0.144 := by
    have he : (Ledger.cost 253 : ℝ) ≤ Ledger.cost 129 + 144000000000 := by
      exact_mod_cast Ledger.endpoints.2.2.1
    unfold Ledger.charge
    linarith only [he]
  rw [dates.2.1] at ht
  exact hg.trans (ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hc (by linarith only [h.floor]))))

#print axioms state
#print axioms gain
#print axioms State.net

end CollatzLocal.Narrow.Fourth.Half
end



