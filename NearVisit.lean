module

public import NearOpen
import all ClockFlow
import all HalfFlow
import all HalfInitial

/-!
# A 20999-clock visit from the joint score

Transfer a monotone lower threshold as far as generation 129,
or stop earlier when the target lies in one of the preceding
four blocks. Only the remaining comparison needs the full cost
of a general nonnegative time test.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens.Level.FixedTime Five Active
open Half (State)
set_option exponentiation.threshold 210000
set_option maxRecDepth 8192
attribute [local irreducible] family central total booked Active.clock fine

namespace JointClock.Near
variable {A : Finset BWord} {β : BWord → ℝ} {t S i j K k : ℕ}

private theorem included {k n i S : ℕ} (he : k + n = K)
    (ht : 2 * k ≤ S + 21000 ∧ S ≤ 2 * k + 58000)
    (hi : 2*n-1 < i) (hu : i ≤ 2*n + 130000) :
    finalMark short K (S+i) = 1 := by
  have he' : 2 * (K+24690) = 2*k + 2*n + 49380 := by rw [← he]; ring
  simp only [finalMark, short, clockWindow, he']
  rw [ite_eq_left (by omega)]

theorem median (hl : k ≤ K) (hu : K ≤ 400000000) (S : ℕ) :
    0.499 * trimmed k S ≤ waitAvg (K-k) (finalMark short K) S := by
  rw [trimmed]
  split
  · rename_i ht
    have hl' := hl
    rcases hl.eq_or_lt with rfl | hk
    · rw [Nat.sub_self,waitAvg_zero]
      change (0.499 : ℝ) * 1 ≤ clockWindow (k + 24690) S
      rw [clockWindow,ite_eq_left (by omega)]
      norm_num
    let n := K-k
    have hn : 0 < n := by unfold n; omega
    have he : k + n = K := Nat.add_sub_of_le hl'
    have hm := seed_half (h := n) (S := 2*n-1) (by omega)
    rw [← waitAvg_complement] at hm
    have hi := waitAvg_interval (t := S) (L := 2*n-1) (R := 2*n+130000)
      (final_test short K) n (fun _ hi hu => included he ht hi hu)
    have hr := Half.tail n (by unfold n;omega)
    change 0.499 * 1 ≤ waitAvg n (finalMark short K) S
    linarith only [hm,hi,hr]
  rw [mul_zero]
  exact ((final_test short K).avg _ _).1

private theorem one_step (h : State A β t) (hl : 125 ≤ j) (hu : j < 129)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    Active.clock A β t j (waitAvg (K - d (j+3)) (finalMark short K)) ≤
      booked A β t j + pending short A β t j K + 0.144 * total A β t 144 := by
  have hq : curQ j ≤ K - d j := Nat.sub_le_sub_right hk _
  have hqt : K - d j ≤ nextQ j := Nat.sub_le_sub_right hK _
  have hp := Half.State.pairing h hl (by omega : j < 253) hq hqt (final_test short K) (δ := 0)
    (by simpa using forecastF_nonneg j)
  have h₁ : d j ≤ d (j+3) := d_le (by omega) (by omega)
  rw [show K - d j - curQ j = K - d (j+3) by unfold curQ; omega,
    hist_pair_sum h.laws.seed β t (by omega : j ≤ 256) (K - d j)
      (fun S => suffixLaw (K - d j) S (finalMark short K)),sub_zero] at hp
  have hb : Half.Ledger.cost (j+1) ≤ Half.Ledger.cost j + 144000000000 := by
    interval_cases j <;> decide +kernel
  have hc : Half.Ledger.charge (j+1) - Half.Ledger.charge j ≤ 0.144 := by
    have he : (Half.Ledger.cost (j+1) : ℝ) ≤ Half.Ledger.cost j + 144000000000 :=
      by exact_mod_cast hb
    unfold Half.Ledger.charge
    linarith only [he]
  simp only [pending,row,branch,mul_assoc] at hp ⊢
  linarith only [hp,mul_le_mul_of_nonneg_right hc
    (by linarith only [h.floor] : 0 ≤ total A β t 144)]

private theorem remaining (h : State A β t) (hl : 125 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    Active.clock A β t (min j 129) (waitAvg (K - d (min j 129 + 3)) (finalMark short K)) ≤
      booked A β t j + pending short A β t j K + 0.144 * total A β t 144 := by
  rcases lt_or_ge j 129 with h₁ | h₁
  · rw [min_eq_left h₁.le]
    exact one_step h hl h₁ hk hK
  rw [min_eq_right h₁]
  have hh := late_transport (c := short) h (by decide : 125 ≤ 129) h₁ hu hk hK
  have hc : Half.Ledger.charge 253 - Half.Ledger.charge 129 ≤ 0.144 := by
    have he : (Half.Ledger.cost 253 : ℝ) ≤ Half.Ledger.cost 129 + 144000000000 :=
      by exact_mod_cast Half.Ledger.endpoints.2.2.1
    unfold Half.Ledger.charge
    linarith only [he]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by linarith only [h.floor])))

theorem positive (h : State A β t) (hl : 125 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.00465 ≤ booked A β t j + pending short A β t j K := by
  have hm : 125 ≤ min j 129 := by omega
  have ht := remaining h hl hu hk hK
  have hbase := (d_le (by omega : min j 129+3 ≤ j+3) (by omega)).trans hk
  have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
    (Mid.final_date.trans_le (by decide)))
  have hg := clock_scaled h.laws.weighted (by omega : min j 129 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by omega)) (by norm_num : (0.499 : ℝ) ≤ 1)
    (trim_test _) ((final_test short K).avg _) (median hbase hmax)
  linarith only [hg,ht,start h hm (by omega),h.floor]

end JointClock.Near

namespace Joint
open JointClock

variable {z t N : ℕ}

theorem Full.visit20999 (h : Full t) (ht : 1 ≤ t) (hn : 2 ^ (141000 : ℕ) * t ≤ N) :
    Visit 20999 120 N t := by
  refine by_estimate Near.short 125 141000 (by decide) (by decide) ?_ ?_ h ht hn
  · rw [show d (125+3) = 388371 by decide +kernel]
    norm_num [Near.short]
  exact fun r hl hu hk hK => Near.positive r hl hu hk hK

theorem Full.visit20999_from (h : Full z) (ht : 1 ≤ t) (he : t % 3^2400 = z)
    (hn : 2 ^ (141000 : ℕ) * t ≤ N) : Visit 20999 120 N t :=
  (h.lift he).visit20999 ht hn

#print axioms Full.visit20999
#print axioms Full.visit20999_from

end Joint

end CollatzLocal.Narrow.Fourth
end
