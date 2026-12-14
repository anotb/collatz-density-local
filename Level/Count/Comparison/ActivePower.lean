module

public import Level.Count.Comparison.ActiveDefs
public import Level.Count.Forecast.ForecastLedger
public import Level.Five.BandBound

/-!
# Eight conductor bands at generations 77 through 143

The retained energy on each band is bounded by a difference of fourth
inverse powers. Round the eight energies upwards in units of 10⁻²⁴.
After multiplying by the number of parent clocks, compare their sum
directly to the squared scalar ledger entry.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

namespace ActivePower

/-- The per-band character estimate used by the finite comparison. -/
def Rule (c : ℕ) (C : ℝ) (hw : ℕ → ℕ → Prop) : Prop :=
  ∀ {m n q H W : ℕ}, m < n → n ≤ q → 0 < H → 317 * n ≤ 200 * H → hw H W →
    700 + winHi H W ≤ m → winLo H W ≤ winHi H W →
    BandBound m n (refDensity q)
      (C * (1 / ((m - winHi H W : ℕ) : ℝ) ^ 4 -
        1 / ((m + 1 - winLo H W : ℕ) : ℝ) ^ 4)) (2 * (2 / 2 ^ c))

def factor (j : ℕ) := if j < 79 then 51 else 75
def barrier (j : ℕ) := if j < 79 then 29 else 44
def checkWidth (j H W : ℕ) : Prop :=
  if j < 79 then 7 * (29 + 1) * H ≤ 20 * W ^ 2 else 16 * H ≤ W ^ 2

instance (j H W : ℕ) : Decidable (checkWidth j H W) := by
  unfold checkWidth
  split <;> infer_instance

def width (j : ℕ) := (nextQ j - curQ j + 7) / 8

def cut (j i : ℕ) := min (nextQ j) (curQ j + i * width j)

def bits (j i : ℕ) := (317 * cut j (i + 1) + 199) / 200

-- Twelve bits per radius, starting at band zero of generation 77.
set_option linter.style.longLine false in
def radius (j i : ℕ) := ((0x8067e57c37a177e75a7367107d47af78a76473d7156ed6c379c77e7607427237036e36c376f74c7297046df6b969266a73a71c6fe6df6bf69f67e65d70d6ec6ca6a868566263d6186db6c16a668a66e6526356176b46946746536326105ed5c968466964e6326155f85db5bd65c63e6206015e25c25a157f6306185ff5e65cd5b459957f60c5f05d35b55975795595395e25ca5b159857e56454952e5be5a458856d5505335164f759758156b55553e52750f4f757755e54452950e4f24d64b955253c52550f4f74e04c84af53251a5014e84cf4b449a47e50f4fb4e74d34be4a949447e4f34dc4c44ac49347a4614464d14bd4a949447f46a45443e4b549f48947245b44342b41349548447145f44c43942641247c46745243c4264103f83e145f44c43a4274144013ed3d944543141d4093f43df3c93b24294194093f83e73d63c43b24134003ed3d93c53b039b3863f83e83d73c63b53a339137f3e23d03be3ab39838537135d3c93ba3ab39c38d37d36d35c3b53a439238036e35c34933539d38e37f37036035034032f38937936835834633532331037336635834a33c32e31f3103613523423323213102ff2ed34c33f3313233143062f72e833a32b31c30d2fd2ed2dd2cc32731a30e3012f42e72da2cc3173082fa2eb2dc2cd2bd2ad3042f72eb2de2d12c32b62a82f42e62d92cb2bc2ae29f2902e22d72cc2c02b42a829c28f2d42c72ba2ac29f2912822742c32b82ac2a129528827c26f2b52a929c28f2822752672592a529b29128627b27026525929928d28127426825b24e24028a27f27526a25f25424823c27d27226625b24f24223622926f26625c25224823e23322926425924e24223722b21f21325624d24323922f22521a20f24b24123622b22021520a1fe23f23622d22421b2112081fe23422a22021620b2001f51ea22922021720e2041fb1f11e721e21520b2011f71ed1e21d821320b2031fb1f21e91e01d720a2011f81ee1e41da1d01c62001f81ef1e71de1d51cc1c31f71ee1e51dc1d21c91bf1b51ed1e51de1d61ce1c61bd1b51e51dc1d41cb1c21b81af1a51da1d21ca1c21ba1b21aa1a117817116b16415d15514e14716f16a16415e15815214b145 : ℕ) >>> (12 * (8 * (j - 77) + i))) % 4096

def low (j i : ℕ) := cut j i - winHi (bits j i) (radius j i)
def high (j i : ℕ) := cut j i + 1 - winLo (bits j i) (radius j i)

def price (j i : ℕ) :=
  factor j * 1000000000000000000000000 * (high j i ^ 4 - low j i ^ 4) /
    (low j i ^ 4 * high j i ^ 4) + 1

def paid (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => paid j i + price j i

def valid (j i : ℕ) : Bool :=
  decide (curQ j ≤ cut j i ∧ cut j i < cut j (i + 1) ∧ cut j (i + 1) ≤ nextQ j ∧
    0 < bits j i ∧ 317 * cut j (i + 1) ≤ 200 * bits j i ∧ checkWidth j (bits j i) (radius j i) ∧
    700 + winHi (bits j i) (radius j i) ≤ cut j i ∧
    winLo (bits j i) (radius j i) ≤ winHi (bits j i) (radius j i) ∧
    0 < low j i ∧ 0 < high j i ∧
    factor j * 1000000000000000000000000 * high j i ^ 4 ≤
      price j i * (low j i ^ 4 * high j i ^ 4) + factor j * 1000000000000000000000000 * low j i ^ 4)

def row (j : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => valid j i && row j i

def pass (j : ℕ) : Bool :=
  row j 8 && decide (cut j 0 = curQ j ∧ cut j 8 = nextQ j ∧
    376 * (lo j + hi j + 1) * paid j 8 ≤ 1000 * ForecastLedger.e j ^ 2)

def scan : ℕ → Bool
  | 0 => true
  | n + 1 => pass (n + 77) && scan n

private theorem valid_at {j i n : ℕ} (h : row j n = true) (hi : i < n) :
    valid j i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [row, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h'
    · exact h.1
    exact ih h.2 h'

private theorem pass_at {j n : ℕ} (h : scan n = true) (hl : 77 ≤ j) (hu : j < n + 77) :
    pass j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases eq_or_ne j (n + 77) with rfl | h'
    · exact h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- The kernel evaluates 536 bands, including the integer fourth powers.
theorem checked {j : ℕ} (hl : 77 ≤ j) (hu : j < 144) : pass j = true :=
  pass_at (n := 67) (by decide +kernel) hl hu

private theorem priced {a b p C : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : C * 1000000000000000000000000 * b ^ 4 ≤
      p * (a ^ 4 * b ^ 4) + C * 1000000000000000000000000 * a ^ 4) :
    (C : ℝ) * (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4) ≤ p / (1000000000000000000000000 : ℝ) := by
  have h' : (C : ℝ) * 1000000000000000000000000 * (b : ℝ) ^ 4 ≤
      (p : ℝ) * ((a : ℝ) ^ 4 * (b : ℝ) ^ 4) + (C : ℝ) * 1000000000000000000000000 * (a : ℝ) ^ 4 :=
    by exact_mod_cast h
  field_simp
  linarith only [h']

theorem joined {j : ℕ} (hp : Rule (barrier j) (factor j) (checkWidth j))
    (h : pass j = true) {i : ℕ} (hi : i ≤ 8) :
    BandBound (curQ j) (cut j i) (refDensity (nextQ j))
      (paid j i / (1000000000000000000000000 : ℝ)) ((i : ℝ) * (2 * (2 / 2 ^ barrier j))) := by
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  induction i with
  | zero =>
    simpa only [h.2.1, paid, Nat.cast_zero, zero_div, zero_mul] using
      (BandBound.empty (curQ j) (refDensity (nextQ j)))
  | succ i ih =>
    have hv := valid_at h.1 hi
    rw [valid, decide_eq_true_eq] at hv
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,he⟩ := hv
    have localBound := hp h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have whole := BandBound.join h₀ h₁.le (ih (by omega))
      (localBound.mono (priced h₈ h₉ he) le_rfl)
    refine whole.mono (le_of_eq ?_) (le_of_eq ?_)
    · rw [paid, Nat.cast_add, add_div]
    · rw [Nat.cast_succ, add_mul, one_mul]

theorem ledger {j : ℕ} (hl : 77 ≤ j) (hu : j < 144) :
    √(0.376 * (window j).card * (paid j 8 / (1000000000000000000000000 : ℝ))) ≤
      forecastE j := by
  have h := checked hl hu
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  have h' : 376 * ((lo j : ℝ) + hi j + 1) * paid j 8 ≤ 1000 * (ForecastLedger.e j : ℝ) ^ 2 :=
    by exact_mod_cast h.2.2.2
  rw [card_window (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_one, forecastE]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [h']⟩

theorem paid_exact {j : ℕ} (hl : 77 ≤ j) (hu : j < 144)
    (hp : Rule (barrier j) (factor j) (checkWidth j)) :
    BandBound (curQ j) (nextQ j) (refDensity (nextQ j))
      (paid j 8 / (1000000000000000000000000 : ℝ)) (2 * (16 / 2 ^ barrier j)) := by
  have h := ActivePower.checked hl hu
  have he := ActivePower.joined hp h (le_refl 8)
  rw [ActivePower.pass, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.2.2.1] at he
  exact he.mono le_rfl (le_of_eq (by push_cast; ring))

theorem paid_long (hp : Rule 44 75 (fun H W => 16 * H ≤ W ^ 2)) {j : ℕ}
    (hl : 79 ≤ j) (hu : j < 144) :
    BandBound (curQ j) (nextQ j) (refDensity (nextQ j))
      (paid j 8 / (1000000000000000000000000 : ℝ)) (2 * (16 / 2 ^ 44)) := by
  have h := paid_exact (by omega : 77 ≤ j) hu
  have hw : checkWidth j = fun H W => 16 * H ≤ W ^ 2 := by
    funext H W
    rw [checkWidth, ite_eq_right (not_lt.mpr hl)]
  simp only [ActivePower.barrier, factor, hw, ite_eq_right (not_lt.mpr hl),
    Nat.cast_ofNat] at h
  exact h @hp

theorem paid_short (hp : Rule 29 51 (fun H W => 7 * (29 + 1) * H ≤ 20 * W ^ 2))
    {j : ℕ} (hl : 77 ≤ j) (hu : j < 79) :
    BandBound (curQ j) (nextQ j) (refDensity (nextQ j))
      (paid j 8 / (1000000000000000000000000 : ℝ)) (2 * (16 / 2 ^ 29)) := by
  have h := paid_exact hl (by omega)
  have hw : checkWidth j = fun H W => 7 * (29 + 1) * H ≤ 20 * W ^ 2 := by
    funext H W
    rw [checkWidth, ite_eq_left hu]
  simp only [ActivePower.barrier, factor, hw, ite_eq_left hu, Nat.cast_ofNat] at h
  exact h @hp

end ActivePower

open ActivePower

theorem active_power (hp : Rule 44 75 (fun H W => 16 * H ≤ W ^ 2)) {j : ℕ}
    (hl : 79 ≤ j) (hu : j < 144) :
    ∃ E, BandBound (curQ j) (nextQ j) (refDensity (nextQ j)) E (2 * (16 / 2 ^ 44)) ∧
      √(0.376 * (window j).card * E) ≤ forecastE j :=
  ⟨_, paid_long hp hl hu, ledger (by omega) hu⟩

theorem active_power_short (hp : Rule 29 51 (fun H W => 7 * (29 + 1) * H ≤ 20 * W ^ 2))
    {j : ℕ} (hl : 77 ≤ j) (hu : j < 79) :
    ∃ E, BandBound (curQ j) (nextQ j) (refDensity (nextQ j)) E (2 * (16 / 2 ^ 29)) ∧
      √(0.376 * (window j).card * E) ≤ forecastE j :=
  ⟨_, paid_short hp hl hu, ledger hl (by omega)⟩

end CollatzLocal.Narrow
end
