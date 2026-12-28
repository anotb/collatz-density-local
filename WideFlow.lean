module

public import WideOmitted
public import WideInitial
import all HalfInitial
import all HalfFlow
import all Level.Five.GateNarrowForecastClockLaw
import all Level.Five.GateNarrowForecastApply

/-!
# Propagating the wider test to the last date

From every included starting time the median lower half and an upper
tail leave at least 0.499 probability in the final window. Charge the
same centered energy estimate at each later comparison.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Wide

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

open Half (State dates)


set_option maxRecDepth 8192
attribute [local irreducible] family

variable {A : Finset BWord} {β : BWord → ℝ} {i j t K : ℕ}

theorem transport (h : State A β t) (hl : 125 ≤ i) (hij : i ≤ j)
    (hu : j < 253) (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    Active.clock A β t i (waitAvg (K - d (i+3)) (finalMark K)) ≤
      booked A β t j + pending A β t j K +
      (Half.Ledger.charge 253 - Half.Ledger.charge i) * total A β t 144 := by
  have hq : curQ j ≤ K - d j := Nat.sub_le_sub_right hk _
  have hqt : K - d j ≤ nextQ j := Nat.sub_le_sub_right hK _
  have hp := Half.State.pairing h (hl.trans hij) hu hq hqt (final_test K) (δ := 0)
    (by simpa using forecastF_nonneg j)
  have h₁ : d j ≤ d (j+3) := d_le (by omega) (by omega)
  have ht := h.compare hl hij hu hk (final_test K)
  rw [show K - d j - curQ j = K - d (j+3) by unfold curQ; omega,
    hist_pair_sum h.laws.seed β t (by omega : j ≤ 256) (K - d j)
      (fun S => suffixLaw (K - d j) S (finalMark K)),sub_zero] at hp
  have hc := mul_le_mul_of_nonneg_right
    (Half.State.charge_le (by omega : 125 ≤ j+1) hu (by decide))
    (by linarith only [h.floor] : 0 ≤ total A β t 144)
  simp only [pending,row,branch,mul_assoc] at hp ⊢
  linarith only [hp,ht,hc]

private theorem included {k n i S : ℕ} (he : k + n = K)
    (ht : 2 * k ≤ S + 52000 ∧ S ≤ 2 * k + 58000)
    (hi : 2*n-1 < i) (hu : i ≤ 2*n + 130000) :
    finalMark K (S+i) = 1 := by
  have he' : 2 * (K+9190) = 2*k + 2*n + 18380 := by rw [← he]; ring
  rw [finalMark,clockWindow,he',ite_eq_left (by omega)]

theorem gain (hl : 465529 ≤ K) (hu : K ≤ 400000000) (S : ℕ) :
    0.499 * initial S ≤ waitAvg (K-465529) (finalMark K) S := by
  rw [initial]
  split
  · rename_i ht
    have hl' := hl
    rcases hl.eq_or_lt with rfl | hk
    · rw [Nat.sub_self,waitAvg_zero,finalMark,clockWindow,ite_eq_left (by omega)]
      norm_num
    let n := K-465529
    have hn : 0 < n := by unfold n; omega
    have he : 465529 + n = K := Nat.add_sub_of_le hl'
    have hm := seed_half (h := n) (S := 2*n-1) (by omega)
    rw [← waitAvg_complement] at hm
    have hi := waitAvg_interval (t := S) (L := 2*n-1) (R := 2*n+130000)
      (final_test K) n (fun _ hi hu => included he ht hi hu)
    have hr := Half.tail n (by unfold n;omega)
    change 0.499 * 1 ≤ waitAvg n (finalMark K) S
    linarith only [hm,hi,hr]
  rw [mul_zero]
  exact ((final_test K).avg _ _).1

theorem net (h : State A β t) (hl : 129 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.499 * Active.clock A β t 129 initial ≤
      booked A β t j + pending A β t j K + 0.144 * total A β t 144 := by
  have ht := transport h (by decide : 125 ≤ 129) hl hu hk hK
  have hbase : 465529 ≤ K := dates.2.1.symm.trans_le
    ((d_le (by omega : 129+3 ≤ j+3) (by omega)).trans hk)
  have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
    (Mid.final_date.trans_le (by decide)))
  have hg := clock_scaled h.laws.weighted (by decide : 129 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by decide)) (by norm_num : (0.499 : ℝ) ≤ 1)
    initial_test ((final_test K).avg _) (gain hbase hmax)
  have hc : Half.Ledger.charge 253 - Half.Ledger.charge 129 ≤ 0.144 := by
    have he : (Half.Ledger.cost 253 : ℝ) ≤ Half.Ledger.cost 129 + 144000000000 := by
      exact_mod_cast Half.Ledger.endpoints.2.2.1
    unfold Half.Ledger.charge
    linarith only [he]
  rw [dates.2.1] at ht
  exact hg.trans (ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hc (by linarith only [h.floor]))))

theorem positive (h : State A β t) (hl : 129 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.022 ≤ booked A β t j + pending A β t j K := by
  linarith only [automatic h,net h hl hu hk hK,h.floor]

#print axioms gain
#print axioms transport
#print axioms net
#print axioms positive

end CollatzLocal.Narrow.Fourth.Wide
end
