module
public import FanRank
public import FanRoot
public import FanExpectation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Explicit moment comparisons by products of integers. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Cash

set_option exponentiation.threshold 600000

theorem ratio {a b n d c e u v : ℕ} (t k : ℕ)
    (hb : 0 < b) (hd : 0 < d) (hc : 0 < c) (_he : 0 < e) (hv : 0 < v)
    (h : a^t * n * e^k * v ≤ u * (b^t * d * c^k)) :
    ((a:ℝ)/b)^t * (n/(d:ℝ)) / ((c:ℝ)/e)^k ≤ u/(v:ℝ) := by
  rw [div_pow,div_pow,div_mul_div_comm,div_eq_mul_inv _ ((c:ℝ)^k/e^k),inv_div,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem one {a b n d c e u v : ℕ} (t : ℕ)
    (hb : 0 < b) (hd : 0 < d) (hc : 0 < c) (he : 0 < e) (hv : 0 < v)
    (h : a^t * n * e * v ≤ u * (b^t * d * c)) :
    ((a:ℝ)/b)^t * (n/(d:ℝ)) / ((c:ℝ)/e) ≤ u/(v:ℝ) := by
  simpa only [pow_one] using ratio (a:=a) (n:=n) (u:=u) t 1 hb hd hc he hv (by simpa using h)

def high (t : ℕ) : ℝ := (10109328494/10000000000:ℝ)^t * (1154928672823/1099511627776)
def right (t : ℕ) : ℝ := (10021310617/10000000000:ℝ)^t * (1109961689556/1099511627776)
def left (t : ℕ) : ℝ := (9979043361/10000000000:ℝ)^t * (1109736750409/1099511627776)
def excess (t : ℕ) : ℝ := (10076124174/10000000000:ℝ)^t * (1137616992240/1099511627776)
def lik (t : ℕ) : ℝ := (981209671262/1000000000000:ℝ)^t * (1155735295363/1099511627776)

theorem high_four :
    high 10650 / (10718/10000:ℝ)^(1820+1:ℕ) ≤ 31/1000000 := by
  simpa only [high,Nat.cast_ofNat] using ratio (a:=10109328494) (n:=1154928672823)
    (u:=31) (v:=1000000) (b:=10000000000) (d:=1099511627776) (c:=10718) (e:=10000)
    10650 (1820+1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms high_four
end Cash
#print axioms Cash.ratio
end CollatzLocal.TritCube.Path.Fan
end
end
